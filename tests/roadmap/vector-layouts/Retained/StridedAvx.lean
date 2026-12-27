-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_x86_64","build_mode":"Debug","cpu":"x86_64_v4","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","allow_light_256_bit","avx","avx2","avx512bw","avx512cd","avx512dq","avx512f","avx512vl","bmi","bmi2","cmov","crc32","cx16","cx8","f16c","false_deps_popcnt","fast_15bytenop","fast_gather","fast_scalar_fsqrt","fast_shld_rotate","fast_variable_crosslane_shuffle","fast_variable_perlane_shuffle","fast_vector_fsqrt","fma","fxsr","idivq_to_divl","lzcnt","macrofusion","mmx","movbe","nopl","popcnt","prefer_256_bit","sahf","slow_3ops_lea","sse","sse2","sse3","sse4_1","sse4_2","ssse3","vzeroupper","x87","xsave"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace StridedAvx

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure word__anon_d8178e8e8c56Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_d8178e8e8c56Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42
  | br50
  | br58

def word__anon_d8178e8e8c56 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
              | .br42 => (do
                match ← ((do
                  let i51 ← pure ((← get).r)
                  let i52 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (6 : BitVec 64)))
                  let i53 ← Zig.intCast false false 64 i52 (safe := false)
                  let i54 ← pure (Zig.shl i53 (48 : BitVec 6))
                  let i55 ← pure (i51 ||| i54)
                  let _i56 ← modify (fun s => { s with r := i55 })
                  pure .br50) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
                | .br50 => (do
                  match ← ((do
                    let i59 ← pure ((← get).r)
                    let i60 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (7 : BitVec 64)))
                    let i61 ← Zig.intCast false false 64 i60 (safe := false)
                    let i62 ← pure (Zig.shl i61 (56 : BitVec 6))
                    let i63 ← pure (i59 ||| i62)
                    let _i64 ← modify (fun s => { s with r := i63 })
                    pure .br58) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit) with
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
    | e => pure e) : Zig.MM word__anon_d8178e8e8c56Locals word__anon_d8178e8e8c56Exit).run' (default : word__anon_d8178e8e8c56Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_d8178e8e8c56

structure word__anon_1292130f2f51Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_1292130f2f51Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34

def word__anon_1292130f2f51 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_1292130f2f51Locals word__anon_1292130f2f51Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_1292130f2f51Locals word__anon_1292130f2f51Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_1292130f2f51Locals word__anon_1292130f2f51Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_1292130f2f51Locals word__anon_1292130f2f51Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_1292130f2f51Locals word__anon_1292130f2f51Exit) with
            | .br34 => (do
              let i42 ← pure ((← get).r)
              pure (.ret i42))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_1292130f2f51Locals word__anon_1292130f2f51Exit).run' (default : word__anon_1292130f2f51Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_1292130f2f51

structure bool300LanesLocals where
  arr : Zig.Ptr
  deriving Inhabited

inductive bool300LanesExit where
  | ret (v : BitVec 64)

def bool300Lanes (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 128 64
  let e ← ((do
    let i1 ← pure (← get).arr
    let i2 ← pure i1
    let _i3 ← (letI : Zig.Enc (Zig.Vec (Bool) 300) := Zig.Vec.x86BoolEnc 300 64; Zig.store (α := Zig.Vec (Bool) 300) 64 i2 ((⟨(set_option maxRecDepth 2912 in #v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false])⟩) : Zig.Vec (Bool) 300))
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 64 (1 : BitVec 64)))
    let _i5 ← (letI : Zig.Enc (Zig.Vec (Bool) 300) := Zig.Vec.x86BoolEnc 300 64; Zig.store (α := Zig.Vec (Bool) 300) 64 i4 ((⟨(set_option maxRecDepth 2912 in #v[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])⟩) : Zig.Vec (Bool) 300))
    let i6 ← Zig.callM (Zig.ptrProject i1 (·.elem 64 (1 : BitVec 64)))
    let i7 ← pure i6
    let i8 ← pure (p0 &&& (1 : BitVec 64))
    let i9 ← pure (i8 != (0 : BitVec 64))
    let _i10 ← Zig.storeLane (α := Bool) 38 1 299 i7 i9
    let i11 ← Zig.callM (Zig.ptrProject i1 (·.elem 64 (1 : BitVec 64)))
    let i12 ← pure i11
    let i13 ← pure (p0 &&& (2 : BitVec 64))
    let i14 ← pure (i13 != (0 : BitVec 64))
    let _i15 ← Zig.storeLane (α := Bool) 38 1 3 i12 i14
    let i16 ← pure (i1)
    let i17 ← pure (i16)
    let i18 ← Zig.callM (Zig.ptrProject i17 (·.elem 1 (64 : BitVec 64)))
    let i19 ← pure (i18)
    let i20 ← Zig.callM (word__anon_d8178e8e8c56 i19)
    let i21 ← pure (i16)
    let i22 ← Zig.callM (Zig.ptrProject i21 (·.elem 1 (96 : BitVec 64)))
    let i23 ← pure (i22)
    let i24 ← Zig.callM (word__anon_1292130f2f51 i23)
    let i25 ← pure (i20 ^^^ i24)
    let i26 ← Zig.callM (Zig.ptrProject i1 (·.elem 64 (1 : BitVec 64)))
    let i27 ← pure i26
    let i28 ← Zig.loadLane (Bool) 38 1 299 i27
    let i29 ← pure (if i28 then 1 else 0 : BitVec 1)
    let i30 ← Zig.intCast false false 64 i29 (safe := false)
    let i31 ← pure (Zig.shl i30 (40 : BitVec 6))
    let i32 ← pure (i25 ^^^ i31)
    let i33 ← Zig.loadLane (Bool) 38 1 299 i7
    let i34 ← pure (if i33 then 1 else 0 : BitVec 1)
    let i35 ← Zig.intCast false false 64 i34 (safe := false)
    let i36 ← pure (Zig.shl i35 (41 : BitVec 6))
    let i37 ← pure (i32 ^^^ i36)
    let i38 ← pure (Zig.addWrap i37 (64 : BitVec 64))
    pure (.ret i38)) : Zig.MM bool300LanesLocals bool300LanesExit).run' { (default : bool300LanesLocals) with arr := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] bool300Lanes

structure bool300SecondLocals where
  buf : Zig.Ptr
  arr : Zig.Ptr
  deriving Inhabited

inductive bool300SecondExit where
  | ret (v : BitVec 64)
  | br3
  | br8
  | br14
  | br20
  | br26
  | br32
  | br38
  | br44

def bool300Second (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 64 64
  let s54 ← Zig.allocStack 128 64
  let e ← ((do
    let i1 ← pure (← get).buf
    let _i2 ← Zig.store (α := Vector (BitVec 8) 64) 64 i1 (#v[(60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8), (60 : BitVec 8)] : Vector (BitVec 8) 64)
    match ← ((do
      let i4 ← pure i1
      let i5 ← pure (Zig.trunc 8 p0)
      let _i6 ← Zig.store (α := BitVec 8) 64 i4 i5
      pure .br3) : Zig.MM bool300SecondLocals bool300SecondExit) with
    | .br3 => (do
      match ← ((do
        let i9 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (1 : BitVec 64)))
        let i10 ← pure (Zig.shr false p0 (8 : BitVec 6))
        let i11 ← pure (Zig.trunc 8 i10)
        let _i12 ← Zig.store (α := BitVec 8) 1 i9 i11
        pure .br8) : Zig.MM bool300SecondLocals bool300SecondExit) with
      | .br8 => (do
        match ← ((do
          let i15 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
          let i16 ← pure (Zig.shr false p0 (16 : BitVec 6))
          let i17 ← pure (Zig.trunc 8 i16)
          let _i18 ← Zig.store (α := BitVec 8) 2 i15 i17
          pure .br14) : Zig.MM bool300SecondLocals bool300SecondExit) with
        | .br14 => (do
          match ← ((do
            let i21 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (3 : BitVec 64)))
            let i22 ← pure (Zig.shr false p0 (24 : BitVec 6))
            let i23 ← pure (Zig.trunc 8 i22)
            let _i24 ← Zig.store (α := BitVec 8) 1 i21 i23
            pure .br20) : Zig.MM bool300SecondLocals bool300SecondExit) with
          | .br20 => (do
            match ← ((do
              let i27 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (4 : BitVec 64)))
              let i28 ← pure (Zig.shr false p0 (32 : BitVec 6))
              let i29 ← pure (Zig.trunc 8 i28)
              let _i30 ← Zig.store (α := BitVec 8) 4 i27 i29
              pure .br26) : Zig.MM bool300SecondLocals bool300SecondExit) with
            | .br26 => (do
              match ← ((do
                let i33 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (5 : BitVec 64)))
                let i34 ← pure (Zig.shr false p0 (40 : BitVec 6))
                let i35 ← pure (Zig.trunc 8 i34)
                let _i36 ← Zig.store (α := BitVec 8) 1 i33 i35
                pure .br32) : Zig.MM bool300SecondLocals bool300SecondExit) with
              | .br32 => (do
                match ← ((do
                  let i39 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (6 : BitVec 64)))
                  let i40 ← pure (Zig.shr false p0 (48 : BitVec 6))
                  let i41 ← pure (Zig.trunc 8 i40)
                  let _i42 ← Zig.store (α := BitVec 8) 2 i39 i41
                  pure .br38) : Zig.MM bool300SecondLocals bool300SecondExit) with
                | .br38 => (do
                  match ← ((do
                    let i45 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (7 : BitVec 64)))
                    let i46 ← pure (Zig.shr false p0 (56 : BitVec 6))
                    let i47 ← pure (Zig.trunc 8 i46)
                    let _i48 ← Zig.store (α := BitVec 8) 1 i45 i47
                    pure .br44) : Zig.MM bool300SecondLocals bool300SecondExit) with
                  | .br44 => (do
                    let i50 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (37 : BitVec 64)))
                    let _i51 ← Zig.store (α := BitVec 8) 1 i50 (15 : BitVec 8)
                    let i52 ← pure (i1)
                    let i53 ← Zig.callM ((letI : Zig.Enc (Zig.Vec (Bool) 300) := Zig.Vec.x86BoolEnc 300 64; Zig.load (Zig.Vec (Bool) 300) 64 (i52.elem 64 (0 : BitVec 64))))
                    let i54 ← pure (← get).arr
                    let i55 ← pure i54
                    let _i56 ← (letI : Zig.Enc (Zig.Vec (Bool) 300) := Zig.Vec.x86BoolEnc 300 64; Zig.store (α := Zig.Vec (Bool) 300) 64 i55 ((⟨(set_option maxRecDepth 2912 in #v[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])⟩) : Zig.Vec (Bool) 300))
                    let i57 ← Zig.callM (Zig.ptrProject i54 (·.elem 64 (1 : BitVec 64)))
                    let _i58 ← (letI : Zig.Enc (Zig.Vec (Bool) 300) := Zig.Vec.x86BoolEnc 300 64; Zig.store (α := Zig.Vec (Bool) 300) 64 i57 i53)
                    let i59 ← pure (i54)
                    let i60 ← pure (i59)
                    let i61 ← Zig.callM (Zig.ptrProject i60 (·.elem 1 (64 : BitVec 64)))
                    let i62 ← pure (i61)
                    let i63 ← Zig.callM (word__anon_d8178e8e8c56 i62)
                    let i64 ← pure (i59)
                    let i65 ← Zig.callM (Zig.ptrProject i64 (·.elem 1 (96 : BitVec 64)))
                    let i66 ← pure (i65)
                    let i67 ← Zig.callM (word__anon_1292130f2f51 i66)
                    let i68 ← pure (i63 ^^^ i67)
                    let i69 ← pure (Zig.addWrap i68 (64 : BitVec 64))
                    pure (.ret i69))
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM bool300SecondLocals bool300SecondExit).run' { (default : bool300SecondLocals) with buf := s1, arr := s54 }
  Zig.free s54
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bool300Second

structure bool520SecondLocals where
  buf : Zig.Ptr
  arr : Zig.Ptr
  deriving Inhabited

inductive bool520SecondExit where
  | ret (v : BitVec 64)
  | br3
  | br8
  | br14
  | br20
  | br26
  | br32
  | br38
  | br44

def bool520Second (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 128 64
  let s52 ← Zig.allocStack 256 64
  let e ← ((do
    let i1 ← pure (← get).buf
    let _i2 ← Zig.store (α := Vector (BitVec 8) 128) 64 i1 ((set_option maxRecDepth 1536 in #v[(105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8), (105 : BitVec 8)]) : Vector (BitVec 8) 128)
    match ← ((do
      let i4 ← pure i1
      let i5 ← pure (Zig.trunc 8 p0)
      let _i6 ← Zig.store (α := BitVec 8) 64 i4 i5
      pure .br3) : Zig.MM bool520SecondLocals bool520SecondExit) with
    | .br3 => (do
      match ← ((do
        let i9 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (1 : BitVec 64)))
        let i10 ← pure (Zig.shr false p0 (8 : BitVec 6))
        let i11 ← pure (Zig.trunc 8 i10)
        let _i12 ← Zig.store (α := BitVec 8) 1 i9 i11
        pure .br8) : Zig.MM bool520SecondLocals bool520SecondExit) with
      | .br8 => (do
        match ← ((do
          let i15 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
          let i16 ← pure (Zig.shr false p0 (16 : BitVec 6))
          let i17 ← pure (Zig.trunc 8 i16)
          let _i18 ← Zig.store (α := BitVec 8) 2 i15 i17
          pure .br14) : Zig.MM bool520SecondLocals bool520SecondExit) with
        | .br14 => (do
          match ← ((do
            let i21 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (3 : BitVec 64)))
            let i22 ← pure (Zig.shr false p0 (24 : BitVec 6))
            let i23 ← pure (Zig.trunc 8 i22)
            let _i24 ← Zig.store (α := BitVec 8) 1 i21 i23
            pure .br20) : Zig.MM bool520SecondLocals bool520SecondExit) with
          | .br20 => (do
            match ← ((do
              let i27 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (4 : BitVec 64)))
              let i28 ← pure (Zig.shr false p0 (32 : BitVec 6))
              let i29 ← pure (Zig.trunc 8 i28)
              let _i30 ← Zig.store (α := BitVec 8) 4 i27 i29
              pure .br26) : Zig.MM bool520SecondLocals bool520SecondExit) with
            | .br26 => (do
              match ← ((do
                let i33 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (5 : BitVec 64)))
                let i34 ← pure (Zig.shr false p0 (40 : BitVec 6))
                let i35 ← pure (Zig.trunc 8 i34)
                let _i36 ← Zig.store (α := BitVec 8) 1 i33 i35
                pure .br32) : Zig.MM bool520SecondLocals bool520SecondExit) with
              | .br32 => (do
                match ← ((do
                  let i39 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (6 : BitVec 64)))
                  let i40 ← pure (Zig.shr false p0 (48 : BitVec 6))
                  let i41 ← pure (Zig.trunc 8 i40)
                  let _i42 ← Zig.store (α := BitVec 8) 2 i39 i41
                  pure .br38) : Zig.MM bool520SecondLocals bool520SecondExit) with
                | .br38 => (do
                  match ← ((do
                    let i45 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (7 : BitVec 64)))
                    let i46 ← pure (Zig.shr false p0 (56 : BitVec 6))
                    let i47 ← pure (Zig.trunc 8 i46)
                    let _i48 ← Zig.store (α := BitVec 8) 1 i45 i47
                    pure .br44) : Zig.MM bool520SecondLocals bool520SecondExit) with
                  | .br44 => (do
                    let i50 ← pure (i1)
                    let i51 ← Zig.callM ((letI : Zig.Enc (Zig.Vec (Bool) 520) := Zig.Vec.x86BoolEnc 520 64; Zig.load (Zig.Vec (Bool) 520) 64 (i50.elem 128 (0 : BitVec 64))))
                    let i52 ← pure (← get).arr
                    let i53 ← pure i52
                    let _i54 ← (letI : Zig.Enc (Zig.Vec (Bool) 520) := Zig.Vec.x86BoolEnc 520 64; Zig.store (α := Zig.Vec (Bool) 520) 64 i53 ((⟨(set_option maxRecDepth 4672 in #v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false])⟩) : Zig.Vec (Bool) 520))
                    let i55 ← Zig.callM (Zig.ptrProject i52 (·.elem 128 (1 : BitVec 64)))
                    let _i56 ← (letI : Zig.Enc (Zig.Vec (Bool) 520) := Zig.Vec.x86BoolEnc 520 64; Zig.store (α := Zig.Vec (Bool) 520) 64 i55 i51)
                    let i57 ← pure (i52)
                    let i58 ← pure (i57)
                    let i59 ← Zig.callM (Zig.ptrProject i58 (·.elem 1 (128 : BitVec 64)))
                    let i60 ← pure (i59)
                    let i61 ← Zig.callM (word__anon_d8178e8e8c56 i60)
                    let i62 ← Zig.callM (Zig.load (BitVec 8) 1 (i57.elem 1 (192 : BitVec 64)))
                    let i63 ← Zig.intCast false false 64 i62 (safe := false)
                    let i64 ← pure (Zig.shl i63 (56 : BitVec 6))
                    let i65 ← pure (i61 ^^^ i64)
                    let i66 ← pure (Zig.addWrap i65 (128 : BitVec 64))
                    pure (.ret i66))
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM bool520SecondLocals bool520SecondExit).run' { (default : bool520SecondLocals) with buf := s1, arr := s52 }
  Zig.free s52
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bool520Second

structure f80x5LanesLocals where
  arr : Zig.Ptr
  deriving Inhabited

inductive f80x5LanesExit where
  | ret (v : BitVec 64)

def f80x5Lanes (p0 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 256 64
  let e ← ((do
    let i1 ← pure (← get).arr
    let i2 ← pure i1
    let _i3 ← (letI : Zig.Enc (Zig.Vec (Zig.F80) 5) := @Zig.Vec.stridedEnc (Zig.F80) ((inferInstance : Zig.Enc (Zig.F80))) 5 64; Zig.store (α := Zig.Vec (Zig.F80) 5) 64 i2 ((⟨#v[(Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80)]⟩) : Zig.Vec (Zig.F80) 5))
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 128 (1 : BitVec 64)))
    let _i5 ← (letI : Zig.Enc (Zig.Vec (Zig.F80) 5) := @Zig.Vec.stridedEnc (Zig.F80) ((inferInstance : Zig.Enc (Zig.F80))) 5 64; Zig.store (α := Zig.Vec (Zig.F80) 5) 64 i4 ((⟨#v[(Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80)]⟩) : Zig.Vec (Zig.F80) 5))
    let i6 ← Zig.callM (Zig.ptrProject i1 (·.elem 128 (1 : BitVec 64)))
    let i7 ← pure i6
    let i8 ← Zig.Float.convChk .f80 p0
    let _i9 ← Zig.store (α := Zig.F80) 16 (i7.add 64) i8
    let i10 ← pure (i1)
    let i11 ← pure (i10)
    let i12 ← Zig.callM (Zig.ptrProject i11 (·.elem 1 (192 : BitVec 64)))
    let i13 ← pure (i12)
    let i14 ← Zig.callM (word__anon_d8178e8e8c56 i13)
    let i15 ← pure (Zig.addWrap i14 (128 : BitVec 64))
    pure (.ret i15)) : Zig.MM f80x5LanesLocals f80x5LanesExit).run' { (default : f80x5LanesLocals) with arr := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] f80x5Lanes

structure f80x5SecondLocals where
  arr : Zig.Ptr
  deriving Inhabited

inductive f80x5SecondExit where
  | ret (v : BitVec 64)

def f80x5Second (p0 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let s4 ← Zig.allocStack 256 64
  let e ← ((do
    let i1 ← Zig.Float.convChk .f80 p0
    let i2 ← pure (#v[(Zig.Float.ofBits (906685141338935026253824 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (906703588083008735805440 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (906708199769027163193344 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (906722034827082445357056 : BitVec 80) : Zig.F80), i1] : Vector (Zig.F80) 5)
    let i3 ← pure (⟨i2⟩ : Zig.Vec (Zig.F80) 5)
    let i4 ← pure (← get).arr
    let i5 ← pure i4
    let _i6 ← (letI : Zig.Enc (Zig.Vec (Zig.F80) 5) := @Zig.Vec.stridedEnc (Zig.F80) ((inferInstance : Zig.Enc (Zig.F80))) 5 64; Zig.store (α := Zig.Vec (Zig.F80) 5) 64 i5 ((⟨#v[(Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302245289961712575840256 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302259125019767858003968 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302261430862777071697920 : BitVec 80) : Zig.F80)]⟩) : Zig.Vec (Zig.F80) 5))
    let i7 ← Zig.callM (Zig.ptrProject i4 (·.elem 128 (1 : BitVec 64)))
    let _i8 ← (letI : Zig.Enc (Zig.Vec (Zig.F80) 5) := @Zig.Vec.stridedEnc (Zig.F80) ((inferInstance : Zig.Enc (Zig.F80))) 5 64; Zig.store (α := Zig.Vec (Zig.F80) 5) 64 i7 i3)
    let i9 ← pure (i4)
    let i10 ← pure (i9)
    let i11 ← Zig.callM (Zig.ptrProject i10 (·.elem 1 (192 : BitVec 64)))
    let i12 ← pure (i11)
    let i13 ← Zig.callM (word__anon_d8178e8e8c56 i12)
    let i14 ← pure (Zig.addWrap i13 (128 : BitVec 64))
    pure (.ret i14)) : Zig.MM f80x5SecondLocals f80x5SecondExit).run' { (default : f80x5SecondLocals) with arr := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] f80x5Second

structure u64x5LanesLocals where
  arr : Zig.Ptr
  deriving Inhabited

inductive u64x5LanesExit where
  | ret (v : BitVec 64)

def u64x5Lanes (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 128 64
  let e ← ((do
    let i1 ← pure (← get).arr
    let i2 ← pure i1
    let _i3 ← (letI : Zig.Enc (Zig.Vec (BitVec 64) 5) := @Zig.Vec.stridedEnc (BitVec 64) ((inferInstance : Zig.Enc (BitVec 64))) 5 64; Zig.store (α := Zig.Vec (BitVec 64) 5) 64 i2 ((⟨#v[(7 : BitVec 64), (7 : BitVec 64), (7 : BitVec 64), (7 : BitVec 64), (7 : BitVec 64)]⟩) : Zig.Vec (BitVec 64) 5))
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 64 (1 : BitVec 64)))
    let _i5 ← (letI : Zig.Enc (Zig.Vec (BitVec 64) 5) := @Zig.Vec.stridedEnc (BitVec 64) ((inferInstance : Zig.Enc (BitVec 64))) 5 64; Zig.store (α := Zig.Vec (BitVec 64) 5) 64 i4 ((⟨#v[(9 : BitVec 64), (9 : BitVec 64), (9 : BitVec 64), (9 : BitVec 64), (9 : BitVec 64)]⟩) : Zig.Vec (BitVec 64) 5))
    let i6 ← Zig.callM (Zig.ptrProject i1 (·.elem 64 (1 : BitVec 64)))
    let i7 ← pure i6
    let _i8 ← Zig.store (α := BitVec 64) 8 (i7.add 24) p0
    let i9 ← pure i1
    let i10 ← pure i9
    let i11 ← Zig.load (BitVec 64) 8 (i10.add 32)
    let i12 ← pure (Zig.addWrap i11 p0)
    let _i13 ← Zig.store (α := BitVec 64) 8 (i10.add 32) i12
    let i14 ← pure (i1)
    let i15 ← pure (i14)
    let i16 ← Zig.callM (Zig.ptrProject i15 (·.elem 1 (88 : BitVec 64)))
    let i17 ← pure (i16)
    let i18 ← Zig.callM (word__anon_d8178e8e8c56 i17)
    let i19 ← pure (i14)
    let i20 ← Zig.callM (Zig.ptrProject i19 (·.elem 1 (32 : BitVec 64)))
    let i21 ← pure (i20)
    let i22 ← Zig.callM (word__anon_d8178e8e8c56 i21)
    let i23 ← pure (Zig.addWrap i18 i22)
    let i24 ← Zig.callM (Zig.ptrProject i1 (·.elem 64 (1 : BitVec 64)))
    let i25 ← pure i24
    let i26 ← Zig.load (BitVec 64) 8 (i25.add 24)
    let i27 ← pure (Zig.addWrap i23 i26)
    let i28 ← Zig.load (BitVec 64) 8 (i7.add 24)
    let i29 ← pure (Zig.addWrap i27 i28)
    let i30 ← pure (Zig.addWrap i29 (64 : BitVec 64))
    pure (.ret i30)) : Zig.MM u64x5LanesLocals u64x5LanesExit).run' { (default : u64x5LanesLocals) with arr := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u64x5Lanes

structure u64x5SecondLocals where
  arr : Zig.Ptr
  deriving Inhabited

inductive u64x5SecondExit where
  | ret (v : BitVec 64)

def u64x5Second (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s7 ← Zig.allocStack 128 64
  let e ← ((do
    let i1 ← pure (Zig.addWrap p0 (1 : BitVec 64))
    let i2 ← pure (p0 ^^^ (255 : BitVec 64))
    let i3 ← pure (Zig.shl p0 (1 : BitVec 6))
    let i4 ← pure (Zig.shr false p0 (1 : BitVec 6))
    let i5 ← pure (#v[p0, i1, i2, i3, i4] : Vector (BitVec 64) 5)
    let i6 ← pure (⟨i5⟩ : Zig.Vec (BitVec 64) 5)
    let i7 ← pure (← get).arr
    let i8 ← pure i7
    let _i9 ← (letI : Zig.Enc (Zig.Vec (BitVec 64) 5) := @Zig.Vec.stridedEnc (BitVec 64) ((inferInstance : Zig.Enc (BitVec 64))) 5 64; Zig.store (α := Zig.Vec (BitVec 64) 5) 64 i8 ((⟨#v[(1 : BitVec 64), (2 : BitVec 64), (3 : BitVec 64), (4 : BitVec 64), (5 : BitVec 64)]⟩) : Zig.Vec (BitVec 64) 5))
    let i10 ← Zig.callM (Zig.ptrProject i7 (·.elem 64 (1 : BitVec 64)))
    let _i11 ← (letI : Zig.Enc (Zig.Vec (BitVec 64) 5) := @Zig.Vec.stridedEnc (BitVec 64) ((inferInstance : Zig.Enc (BitVec 64))) 5 64; Zig.store (α := Zig.Vec (BitVec 64) 5) 64 i10 i6)
    let i12 ← pure (i7)
    let i13 ← pure (i12)
    let i14 ← Zig.callM (Zig.ptrProject i13 (·.elem 1 (88 : BitVec 64)))
    let i15 ← pure (i14)
    let i16 ← Zig.callM (word__anon_d8178e8e8c56 i15)
    let i17 ← pure (Zig.addWrap i16 (64 : BitVec 64))
    pure (.ret i17)) : Zig.MM u64x5SecondLocals u64x5SecondExit).run' { (default : u64x5SecondLocals) with arr := s7 }
  Zig.free s7
  match e with
  | .ret v => pure v

attribute [zig_run] u64x5Second

end StridedAvx