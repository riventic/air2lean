-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_x86_64","build_mode":"Debug","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace StridedMem

structure Field where
  tag : BitVec 8
  v : Zig.Vec (BitVec 9) 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Field :=
  Zig.Enc.record 32 16 (fun (v : Field) => (v.tag, v.v)) (fun t => ({ tag := t.1, v := t.2 } : Field)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (@Zig.Vec.stridedEnc (BitVec 9) (Zig.intEncExt .little false 9) 3 16)))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure word__anon_092acf3e97d3Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_092acf3e97d3Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42
  | br50
  | br58

def word__anon_092acf3e97d3 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
              | .br42 => (do
                match ← ((do
                  let i51 ← pure ((← get).r)
                  let i52 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (6 : BitVec 64)))
                  let i53 ← Zig.intCast false false 64 i52 (safe := false)
                  let i54 ← pure (Zig.shl i53 (48 : BitVec 6))
                  let i55 ← pure (i51 ||| i54)
                  let _i56 ← modify (fun s => { s with r := i55 })
                  pure .br50) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
                | .br50 => (do
                  match ← ((do
                    let i59 ← pure ((← get).r)
                    let i60 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (7 : BitVec 64)))
                    let i61 ← Zig.intCast false false 64 i60 (safe := false)
                    let i62 ← pure (Zig.shl i61 (56 : BitVec 6))
                    let i63 ← pure (i59 ||| i62)
                    let _i64 ← modify (fun s => { s with r := i63 })
                    pure .br58) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit) with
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
    | e => pure e) : Zig.MM word__anon_092acf3e97d3Locals word__anon_092acf3e97d3Exit).run' (default : word__anon_092acf3e97d3Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_092acf3e97d3

structure bool70Locals where
  buf : Zig.Ptr
  w : Zig.Ptr
  local131 : Zig.Ptr
  deriving Inhabited

inductive bool70Exit where
  | ret (v : BitVec 64)
  | br4
  | br9
  | br15
  | br21
  | br27
  | br33
  | br39
  | br45

def bool70.part198 (p1 : BitVec 8) (i2 : Zig.Ptr) : Zig.MM bool70Locals bool70Exit := do
  let i51 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (8 : BitVec 64)))
  let i52 ← pure (p1 &&& (63 : BitVec 8))
  let _i53 ← Zig.store (α := BitVec 8) 8 i51 i52
  let i54 ← pure (i2)
  let i55 ← Zig.callM ((letI : Zig.Enc (Zig.Vec (Bool) 70) := Zig.Vec.x86BoolEnc 70 16; Zig.load (Zig.Vec (Bool) 70) 16 (i54.elem 16 (0 : BitVec 64))))
  let i56 ← pure (← get).w
  let i57 ← pure i56
  let _i58 ← (letI : Zig.Enc (Zig.Vec (Bool) 70) := Zig.Vec.x86BoolEnc 70 16; Zig.store (α := Zig.Vec (Bool) 70) 16 i57 i55)
  let i59 ← pure (i56)
  let i60 ← Zig.callR (Zig.vindex i55.lanes (0 : BitVec 64))
  let i61 ← Zig.callR (Zig.vindex i55.lanes (1 : BitVec 64))
  let i62 ← Zig.callR (Zig.vindex i55.lanes (2 : BitVec 64))
  let i63 ← Zig.callR (Zig.vindex i55.lanes (3 : BitVec 64))
  let i64 ← Zig.callR (Zig.vindex i55.lanes (4 : BitVec 64))
  let i65 ← Zig.callR (Zig.vindex i55.lanes (5 : BitVec 64))
  let i66 ← Zig.callR (Zig.vindex i55.lanes (6 : BitVec 64))
  let i67 ← Zig.callR (Zig.vindex i55.lanes (7 : BitVec 64))
  let i68 ← Zig.callR (Zig.vindex i55.lanes (8 : BitVec 64))
  let i69 ← Zig.callR (Zig.vindex i55.lanes (9 : BitVec 64))
  let i70 ← Zig.callR (Zig.vindex i55.lanes (10 : BitVec 64))
  let i71 ← Zig.callR (Zig.vindex i55.lanes (11 : BitVec 64))
  let i72 ← Zig.callR (Zig.vindex i55.lanes (12 : BitVec 64))
  let i73 ← Zig.callR (Zig.vindex i55.lanes (13 : BitVec 64))
  let i74 ← Zig.callR (Zig.vindex i55.lanes (14 : BitVec 64))
  let i75 ← Zig.callR (Zig.vindex i55.lanes (15 : BitVec 64))
  let i76 ← Zig.callR (Zig.vindex i55.lanes (16 : BitVec 64))
  let i77 ← Zig.callR (Zig.vindex i55.lanes (17 : BitVec 64))
  let i78 ← Zig.callR (Zig.vindex i55.lanes (18 : BitVec 64))
  let i79 ← Zig.callR (Zig.vindex i55.lanes (19 : BitVec 64))
  let i80 ← Zig.callR (Zig.vindex i55.lanes (20 : BitVec 64))
  let i81 ← Zig.callR (Zig.vindex i55.lanes (21 : BitVec 64))
  let i82 ← Zig.callR (Zig.vindex i55.lanes (22 : BitVec 64))
  let i83 ← Zig.callR (Zig.vindex i55.lanes (23 : BitVec 64))
  let i84 ← Zig.callR (Zig.vindex i55.lanes (24 : BitVec 64))
  let i85 ← Zig.callR (Zig.vindex i55.lanes (25 : BitVec 64))
  let i86 ← Zig.callR (Zig.vindex i55.lanes (26 : BitVec 64))
  let i87 ← Zig.callR (Zig.vindex i55.lanes (27 : BitVec 64))
  let i88 ← Zig.callR (Zig.vindex i55.lanes (28 : BitVec 64))
  let i89 ← Zig.callR (Zig.vindex i55.lanes (29 : BitVec 64))
  let i90 ← Zig.callR (Zig.vindex i55.lanes (30 : BitVec 64))
  let i91 ← Zig.callR (Zig.vindex i55.lanes (31 : BitVec 64))
  let i92 ← Zig.callR (Zig.vindex i55.lanes (32 : BitVec 64))
  let i93 ← Zig.callR (Zig.vindex i55.lanes (33 : BitVec 64))
  let i94 ← Zig.callR (Zig.vindex i55.lanes (34 : BitVec 64))
  let i95 ← Zig.callR (Zig.vindex i55.lanes (35 : BitVec 64))
  let i96 ← Zig.callR (Zig.vindex i55.lanes (36 : BitVec 64))
  let i97 ← Zig.callR (Zig.vindex i55.lanes (37 : BitVec 64))
  let i98 ← Zig.callR (Zig.vindex i55.lanes (38 : BitVec 64))
  let i99 ← Zig.callR (Zig.vindex i55.lanes (39 : BitVec 64))
  let i100 ← Zig.callR (Zig.vindex i55.lanes (40 : BitVec 64))
  let i101 ← Zig.callR (Zig.vindex i55.lanes (41 : BitVec 64))
  let i102 ← Zig.callR (Zig.vindex i55.lanes (42 : BitVec 64))
  let i103 ← Zig.callR (Zig.vindex i55.lanes (43 : BitVec 64))
  let i104 ← Zig.callR (Zig.vindex i55.lanes (44 : BitVec 64))
  let i105 ← Zig.callR (Zig.vindex i55.lanes (45 : BitVec 64))
  let i106 ← Zig.callR (Zig.vindex i55.lanes (46 : BitVec 64))
  let i107 ← Zig.callR (Zig.vindex i55.lanes (47 : BitVec 64))
  let i108 ← Zig.callR (Zig.vindex i55.lanes (48 : BitVec 64))
  let i109 ← Zig.callR (Zig.vindex i55.lanes (49 : BitVec 64))
  let i110 ← Zig.callR (Zig.vindex i55.lanes (50 : BitVec 64))
  let i111 ← Zig.callR (Zig.vindex i55.lanes (51 : BitVec 64))
  let i112 ← Zig.callR (Zig.vindex i55.lanes (52 : BitVec 64))
  let i113 ← Zig.callR (Zig.vindex i55.lanes (53 : BitVec 64))
  let i114 ← Zig.callR (Zig.vindex i55.lanes (54 : BitVec 64))
  let i115 ← Zig.callR (Zig.vindex i55.lanes (55 : BitVec 64))
  let i116 ← Zig.callR (Zig.vindex i55.lanes (56 : BitVec 64))
  let i117 ← Zig.callR (Zig.vindex i55.lanes (57 : BitVec 64))
  let i118 ← Zig.callR (Zig.vindex i55.lanes (58 : BitVec 64))
  let i119 ← Zig.callR (Zig.vindex i55.lanes (59 : BitVec 64))
  let i120 ← Zig.callR (Zig.vindex i55.lanes (60 : BitVec 64))
  let i121 ← Zig.callR (Zig.vindex i55.lanes (61 : BitVec 64))
  let i122 ← Zig.callR (Zig.vindex i55.lanes (62 : BitVec 64))
  let i123 ← Zig.callR (Zig.vindex i55.lanes (63 : BitVec 64))
  let i124 ← Zig.callR (Zig.vindex i55.lanes (64 : BitVec 64))
  let i125 ← Zig.callR (Zig.vindex i55.lanes (65 : BitVec 64))
  let i126 ← Zig.callR (Zig.vindex i55.lanes (66 : BitVec 64))
  let i127 ← Zig.callR (Zig.vindex i55.lanes (67 : BitVec 64))
  let i128 ← Zig.callR (Zig.vindex i55.lanes (68 : BitVec 64))
  let i129 ← Zig.callR (Zig.vindex i55.lanes (69 : BitVec 64))
  let i130 ← pure ((set_option maxRecDepth 1072 in #v[i60, i61, i62, i63, i64, i65, i66, i67, i68, i69, i70, i71, i72, i73, i74, i75, i76, i77, i78, i79, i80, i81, i82, i83, i84, i85, i86, i87, i88, i89, i90, i91, i92, i93, i94, i95, i96, i97, i98, i99, i100, i101, i102, i103, i104, i105, i106, i107, i108, i109, i110, i111, i112, i113, i114, i115, i116, i117, i118, i119, i120, i121, i122, i123, i124, i125, i126, i127, i128, i129]) : Vector (Bool) 70)
  let i131 ← pure (← get).local131
  let _i132 ← Zig.store (α := Vector (Bool) 70) 1 i131 i130
  let i133 ← pure (i131)
  let i134 ← pure (i59)
  let i135 ← pure i134
  let i136 ← pure (i135)
  let i137 ← Zig.callM (word__anon_092acf3e97d3 i136)
  let i138 ← Zig.callM (Zig.load (Bool) 1 (i133.elem 1 (64 : BitVec 64)))
  let i139 ← pure (if i138 then 1 else 0 : BitVec 1)
  let i140 ← Zig.intCast false false 64 i139 (safe := false)
  let i141 ← pure (Zig.shl i140 (1 : BitVec 6))
  let i142 ← Zig.callM (Zig.load (Bool) 1 (i133.elem 1 (69 : BitVec 64)))
  let i143 ← pure (if i142 then 1 else 0 : BitVec 1)
  let i144 ← Zig.intCast false false 64 i143 (safe := false)
  let i145 ← pure (i141 ||| i144)
  let i146 ← pure (Zig.addWrap i137 i145)
  pure (.ret i146)

def bool70 (p0 : BitVec 64) (p1 : BitVec 8) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let s56 ← Zig.allocStack 16 16
  let s131 ← Zig.allocStack 70 1
  let e ← ((do
    let i2 ← pure (← get).buf
    let _i3 ← Zig.store (α := Vector (BitVec 8) 16) 16 i2 (#v[(0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 16)
    match ← ((do
      let i5 ← pure i2
      let i6 ← pure (Zig.trunc 8 p0)
      let _i7 ← Zig.store (α := BitVec 8) 16 i5 i6
      pure .br4) : Zig.MM bool70Locals bool70Exit) with
    | .br4 => (do
      match ← ((do
        let i10 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (1 : BitVec 64)))
        let i11 ← pure (Zig.shr false p0 (8 : BitVec 6))
        let i12 ← pure (Zig.trunc 8 i11)
        let _i13 ← Zig.store (α := BitVec 8) 1 i10 i12
        pure .br9) : Zig.MM bool70Locals bool70Exit) with
      | .br9 => (do
        match ← ((do
          let i16 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (2 : BitVec 64)))
          let i17 ← pure (Zig.shr false p0 (16 : BitVec 6))
          let i18 ← pure (Zig.trunc 8 i17)
          let _i19 ← Zig.store (α := BitVec 8) 2 i16 i18
          pure .br15) : Zig.MM bool70Locals bool70Exit) with
        | .br15 => (do
          match ← ((do
            let i22 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (3 : BitVec 64)))
            let i23 ← pure (Zig.shr false p0 (24 : BitVec 6))
            let i24 ← pure (Zig.trunc 8 i23)
            let _i25 ← Zig.store (α := BitVec 8) 1 i22 i24
            pure .br21) : Zig.MM bool70Locals bool70Exit) with
          | .br21 => (do
            match ← ((do
              let i28 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (4 : BitVec 64)))
              let i29 ← pure (Zig.shr false p0 (32 : BitVec 6))
              let i30 ← pure (Zig.trunc 8 i29)
              let _i31 ← Zig.store (α := BitVec 8) 4 i28 i30
              pure .br27) : Zig.MM bool70Locals bool70Exit) with
            | .br27 => (do
              match ← ((do
                let i34 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (5 : BitVec 64)))
                let i35 ← pure (Zig.shr false p0 (40 : BitVec 6))
                let i36 ← pure (Zig.trunc 8 i35)
                let _i37 ← Zig.store (α := BitVec 8) 1 i34 i36
                pure .br33) : Zig.MM bool70Locals bool70Exit) with
              | .br33 => (do
                match ← ((do
                  let i40 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (6 : BitVec 64)))
                  let i41 ← pure (Zig.shr false p0 (48 : BitVec 6))
                  let i42 ← pure (Zig.trunc 8 i41)
                  let _i43 ← Zig.store (α := BitVec 8) 2 i40 i42
                  pure .br39) : Zig.MM bool70Locals bool70Exit) with
                | .br39 => (do
                  match ← ((do
                    let i46 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (7 : BitVec 64)))
                    let i47 ← pure (Zig.shr false p0 (56 : BitVec 6))
                    let i48 ← pure (Zig.trunc 8 i47)
                    let _i49 ← Zig.store (α := BitVec 8) 1 i46 i48
                    pure .br45) : Zig.MM bool70Locals bool70Exit) with
                  | .br45 => (do
                    bool70.part198 p1 i2)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM bool70Locals bool70Exit).run' { (default : bool70Locals) with buf := s2, w := s56, local131 := s131 }
  Zig.free s131
  Zig.free s56
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bool70.part198 bool70

structure f80ImageLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f80ImageExit where
  | ret (v : BitVec 64)

def f80Image (p0 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let s4 ← Zig.allocStack 32 16
  let e ← ((do
    let i1 ← Zig.Float.convChk .f80 p0
    let i2 ← pure (#v[(Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), i1] : Vector (Zig.F80) 2)
    let i3 ← pure (⟨i2⟩ : Zig.Vec (Zig.F80) 2)
    let i4 ← pure (← get).v
    let i5 ← pure i4
    let _i6 ← (letI : Zig.Enc (Zig.Vec (Zig.F80) 2) := @Zig.Vec.stridedEnc (Zig.F80) ((inferInstance : Zig.Enc (Zig.F80))) 2 16; Zig.store (α := Zig.Vec (Zig.F80) 2) 16 i5 i3)
    let i7 ← pure (i4)
    let i8 ← pure (i7)
    let i9 ← Zig.callM (Zig.ptrProject i8 (·.elem 1 (16 : BitVec 64)))
    let i10 ← pure (i9)
    let i11 ← Zig.callM (word__anon_092acf3e97d3 i10)
    pure (.ret i11)) : Zig.MM f80ImageLocals f80ImageExit).run' { (default : f80ImageLocals) with v := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] f80Image

structure word__anon_4cdf288a9540Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_4cdf288a9540Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26

def word__anon_4cdf288a9540 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_4cdf288a9540Locals word__anon_4cdf288a9540Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_4cdf288a9540Locals word__anon_4cdf288a9540Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_4cdf288a9540Locals word__anon_4cdf288a9540Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_4cdf288a9540Locals word__anon_4cdf288a9540Exit) with
          | .br26 => (do
            let i34 ← pure ((← get).r)
            pure (.ret i34))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_4cdf288a9540Locals word__anon_4cdf288a9540Exit).run' (default : word__anon_4cdf288a9540Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_4cdf288a9540

structure fieldsLocals where
  s : Zig.Ptr
  arr : Zig.Ptr
  deriving Inhabited

inductive fieldsExit where
  | ret (v : BitVec 64)
  | br7

def fields (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s17 ← Zig.allocStack 32 16
  let s22 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (Zig.trunc 9 p0)
    let i3 ← pure (Zig.trunc 9 p1)
    let i4 ← pure (#v[i2, i3, (1 : BitVec 9)] : Vector (BitVec 9) 3)
    let i5 ← Zig.intCast false false 24 p1 (safe := false)
    let i6 ← pure (Zig.lt false (8 : BitVec 5) (24 : BitVec 5))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site fieldsLocals 10 .overflow))) : Zig.MM fieldsLocals fieldsExit) with
    | .br7 => (do
      let i12 ← pure (Zig.shl i5 (8 : BitVec 5))
      let i13 ← Zig.intCast false false 24 p0 (safe := false)
      let i14 ← pure (#v[i13, i12] : Vector (BitVec 24) 2)
      let i15 ← pure (⟨i4⟩ : Zig.Vec (BitVec 9) 3)
      let i16 ← pure (⟨i14⟩ : Zig.Vec (BitVec 24) 2)
      let i17 ← pure (← get).s
      let i18 ← Zig.callM (Zig.ptrProject i17 (·.add 16))
      let _i19 ← Zig.store (α := BitVec 8) 1 i18 (7 : BitVec 8)
      let i20 ← pure i17
      let _i21 ← (letI : Zig.Enc (Zig.Vec (BitVec 9) 3) := @Zig.Vec.stridedEnc (BitVec 9) (Zig.intEncExt .little false 9) 3 16; Zig.store (α := Zig.Vec (BitVec 9) 3) 16 i20 i15)
      let i22 ← pure (← get).arr
      let i23 ← pure i22
      let _i24 ← (letI : Zig.Enc (Zig.Vec (BitVec 24) 2) := @Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little false 24) 2 16; Zig.store (α := Zig.Vec (BitVec 24) 2) 16 i23 ((⟨#v[(1 : BitVec 24), (1 : BitVec 24)]⟩) : Zig.Vec (BitVec 24) 2))
      let i25 ← Zig.callM (Zig.ptrProject i22 (·.elem 16 (1 : BitVec 64)))
      let _i26 ← (letI : Zig.Enc (Zig.Vec (BitVec 24) 2) := @Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little false 24) 2 16; Zig.store (α := Zig.Vec (BitVec 24) 2) 16 i25 i16)
      let i27 ← pure (i17)
      let i28 ← pure (i22)
      let i29 ← pure (i27)
      let i30 ← pure i29
      let i31 ← pure (i30)
      let i32 ← Zig.callM (word__anon_4cdf288a9540 i31)
      let i33 ← pure (i28)
      let i34 ← Zig.callM (Zig.ptrProject i33 (·.elem 1 (16 : BitVec 64)))
      let i35 ← pure (i34)
      let i36 ← Zig.callM (word__anon_4cdf288a9540 i35)
      let i37 ← pure (Zig.shl i36 (32 : BitVec 6))
      let i38 ← pure (i32 ||| i37)
      pure (.ret i38))
    | e => pure e) : Zig.MM fieldsLocals fieldsExit).run' { (default : fieldsLocals) with s := s17, arr := s22 }
  Zig.free s22
  Zig.free s17
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fields

structure i24ImageLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i24ImageExit where
  | ret (v : BitVec 64)

def i24Image (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s6 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (Zig.trunc 24 p0)
    let i3 ← pure (Zig.trunc 24 p1)
    let i4 ← pure (#v[i2, i3] : Vector (BitVec 24) 2)
    let i5 ← pure (⟨i4⟩ : Zig.Vec (BitVec 24) 2)
    let i6 ← pure (← get).v
    let i7 ← pure i6
    let _i8 ← (letI : Zig.Enc (Zig.Vec (BitVec 24) 2) := @Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little true 24) 2 16; Zig.store (α := Zig.Vec (BitVec 24) 2) 16 i7 i5)
    let i9 ← pure (i6)
    let i10 ← pure (i9)
    let i11 ← pure i10
    let i12 ← pure (i11)
    let i13 ← Zig.callM (word__anon_092acf3e97d3 i12)
    pure (.ret i13)) : Zig.MM i24ImageLocals i24ImageExit).run' { (default : i24ImageLocals) with v := s6 }
  Zig.free s6
  match e with
  | .ret v => pure v

attribute [zig_run] i24Image

structure i9ImageLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i9ImageExit where
  | ret (v : BitVec 32)

def i9Image (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let s6 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (Zig.trunc 9 p0)
    let i3 ← pure (Zig.trunc 9 p1)
    let i4 ← pure (#v[i2, i3] : Vector (BitVec 9) 2)
    let i5 ← pure (⟨i4⟩ : Zig.Vec (BitVec 9) 2)
    let i6 ← pure (← get).v
    let i7 ← pure i6
    let _i8 ← (letI : Zig.Enc (Zig.Vec (BitVec 9) 2) := @Zig.Vec.stridedEnc (BitVec 9) (Zig.intEncExt .little true 9) 2 16; Zig.store (α := Zig.Vec (BitVec 9) 2) 16 i7 i5)
    let i9 ← pure (i6)
    let i10 ← pure (i9)
    let i11 ← pure i10
    let i12 ← pure (i11)
    let i13 ← Zig.callM (word__anon_4cdf288a9540 i12)
    let i14 ← pure (Zig.trunc 32 i13)
    pure (.ret i14)) : Zig.MM i9ImageLocals i9ImageExit).run' { (default : i9ImageLocals) with v := s6 }
  Zig.free s6
  match e with
  | .ret v => pure v

attribute [zig_run] i9Image

structure u24LoadLocals where
  buf : Zig.Ptr
  local34 : Zig.Ptr
  deriving Inhabited

inductive u24LoadExit where
  | ret (v : BitVec 32)

def u24Load (p0 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 16 16
  let s34 ← Zig.allocStack 12 4
  let e ← ((do
    let i1 ← pure (← get).buf
    let _i2 ← Zig.store (α := Vector (BitVec 8) 16) 16 i1 (#v[(0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 16)
    let i3 ← pure i1
    let i4 ← pure (Zig.trunc 8 p0)
    let _i5 ← Zig.store (α := BitVec 8) 16 i3 i4
    let i6 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (1 : BitVec 64)))
    let i7 ← pure (Zig.shr false p0 (8 : BitVec 6))
    let i8 ← pure (Zig.trunc 8 i7)
    let _i9 ← Zig.store (α := BitVec 8) 1 i6 i8
    let i10 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
    let i11 ← pure (Zig.shr false p0 (16 : BitVec 6))
    let i12 ← pure (Zig.trunc 8 i11)
    let _i13 ← Zig.store (α := BitVec 8) 2 i10 i12
    let i14 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (4 : BitVec 64)))
    let i15 ← pure (Zig.shr false p0 (24 : BitVec 6))
    let i16 ← pure (Zig.trunc 8 i15)
    let _i17 ← Zig.store (α := BitVec 8) 4 i14 i16
    let i18 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (5 : BitVec 64)))
    let i19 ← pure (Zig.shr false p0 (32 : BitVec 6))
    let i20 ← pure (Zig.trunc 8 i19)
    let _i21 ← Zig.store (α := BitVec 8) 1 i18 i20
    let i22 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (6 : BitVec 64)))
    let i23 ← pure (Zig.shr false p0 (40 : BitVec 6))
    let i24 ← pure (Zig.trunc 8 i23)
    let _i25 ← Zig.store (α := BitVec 8) 2 i22 i24
    let i26 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (8 : BitVec 64)))
    let _i27 ← Zig.store (α := BitVec 8) 8 i26 (90 : BitVec 8)
    let i28 ← pure (i1)
    let i29 ← Zig.callM ((letI : Zig.Enc (Zig.Vec (BitVec 24) 3) := @Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little false 24) 3 16; Zig.load (Zig.Vec (BitVec 24) 3) 16 (i28.elem 16 (0 : BitVec 64))))
    let i30 ← Zig.callR (Zig.vindex i29.lanes (0 : BitVec 64))
    let i31 ← Zig.callR (Zig.vindex i29.lanes (1 : BitVec 64))
    let i32 ← Zig.callR (Zig.vindex i29.lanes (2 : BitVec 64))
    let i33 ← pure (#v[i30, i31, i32] : Vector (BitVec 24) 3)
    let i34 ← pure (← get).local34
    let _i35 ← (letI : Zig.Enc (Vector (BitVec 24) 3) := Zig.Enc.vectorWith 3 (Zig.intEncExt .little false 24); Zig.store (α := Vector (BitVec 24) 3) 4 i34 i33)
    let i36 ← pure (i34)
    let i37 ← Zig.callM ((letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (i36.elem 4 (0 : BitVec 64))))
    let i38 ← Zig.callM ((letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (i36.elem 4 (1 : BitVec 64))))
    let i39 ← pure (i37 ^^^ i38)
    let i40 ← Zig.callM ((letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (i36.elem 4 (2 : BitVec 64))))
    let i41 ← pure (Zig.addWrap i39 i40)
    let i42 ← Zig.intCast false false 32 i41 (safe := false)
    pure (.ret i42)) : Zig.MM u24LoadLocals u24LoadExit).run' { (default : u24LoadLocals) with buf := s1, local34 := s34 }
  Zig.free s34
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u24Load

structure u32LastLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u32LastExit where
  | ret (v : BitVec 32)

def u32Last (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s10 ← Zig.allocStack 32 16
  let e ← ((do
    let i1 ← pure (Zig.addWrap p0 (1 : BitVec 32))
    let i2 ← pure (Zig.addWrap p0 (2 : BitVec 32))
    let i3 ← pure (Zig.addWrap p0 (3 : BitVec 32))
    let i4 ← pure (Zig.addWrap p0 (4 : BitVec 32))
    let i5 ← pure (Zig.addWrap p0 (5 : BitVec 32))
    let i6 ← pure (Zig.addWrap p0 (6 : BitVec 32))
    let i7 ← pure (p0 ^^^ (4294967295 : BitVec 32))
    let i8 ← pure (#v[p0, i1, i2, i3, i4, i5, i6, i7] : Vector (BitVec 32) 8)
    let i9 ← pure (⟨i8⟩ : Zig.Vec (BitVec 32) 8)
    let i10 ← pure (← get).v
    let i11 ← pure i10
    let _i12 ← (letI : Zig.Enc (Zig.Vec (BitVec 32) 8) := @Zig.Vec.stridedEnc (BitVec 32) ((inferInstance : Zig.Enc (BitVec 32))) 8 16; Zig.store (α := Zig.Vec (BitVec 32) 8) 16 i11 i9)
    let i13 ← pure (i10)
    let i14 ← pure (i13)
    let i15 ← Zig.callM (Zig.ptrProject i14 (·.elem 1 (28 : BitVec 64)))
    let i16 ← pure (i15)
    let i17 ← Zig.callM (word__anon_4cdf288a9540 i16)
    let i18 ← pure (Zig.trunc 32 i17)
    pure (.ret i18)) : Zig.MM u32LastLocals u32LastExit).run' { (default : u32LastLocals) with v := s10 }
  Zig.free s10
  match e with
  | .ret v => pure v

attribute [zig_run] u32Last

structure u8PairLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u8PairExit where
  | ret (v : BitVec 16)

def u8Pair (p0 : BitVec 8) (p1 : BitVec 8) : Zig.MemM (BitVec 16) := do
  let s4 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (#v[p0, p1] : Vector (BitVec 8) 2)
    let i3 ← pure (⟨i2⟩ : Zig.Vec (BitVec 8) 2)
    let i4 ← pure (← get).v
    let i5 ← pure i4
    let _i6 ← (letI : Zig.Enc (Zig.Vec (BitVec 8) 2) := @Zig.Vec.stridedEnc (BitVec 8) ((inferInstance : Zig.Enc (BitVec 8))) 2 16; Zig.store (α := Zig.Vec (BitVec 8) 2) 16 i5 i3)
    let i7 ← pure (i4)
    let i8 ← Zig.callM (Zig.load (BitVec 8) 1 (i7.elem 1 (0 : BitVec 64)))
    let i9 ← Zig.intCast false false 16 i8 (safe := false)
    let i10 ← Zig.callM (Zig.load (BitVec 8) 1 (i7.elem 1 (1 : BitVec 64)))
    let i11 ← Zig.intCast false false 16 i10 (safe := false)
    let i12 ← pure (Zig.shl i11 (8 : BitVec 4))
    let i13 ← pure (i9 ||| i12)
    pure (.ret i13)) : Zig.MM u8PairLocals u8PairExit).run' { (default : u8PairLocals) with v := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] u8Pair

structure word__anon_8170383b5b43Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_8170383b5b43Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42

def word__anon_8170383b5b43 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_8170383b5b43Locals word__anon_8170383b5b43Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_8170383b5b43Locals word__anon_8170383b5b43Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_8170383b5b43Locals word__anon_8170383b5b43Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_8170383b5b43Locals word__anon_8170383b5b43Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_8170383b5b43Locals word__anon_8170383b5b43Exit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_8170383b5b43Locals word__anon_8170383b5b43Exit) with
              | .br42 => (do
                let i50 ← pure ((← get).r)
                pure (.ret i50))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_8170383b5b43Locals word__anon_8170383b5b43Exit).run' (default : word__anon_8170383b5b43Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_8170383b5b43

structure u9ImageLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9ImageExit where
  | ret (v : BitVec 64)

def u9Image (p0 : BitVec 16) (p1 : BitVec 16) (p2 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s8 ← Zig.allocStack 16 16
  let e ← ((do
    let i3 ← pure (Zig.trunc 9 p0)
    let i4 ← pure (Zig.trunc 9 p1)
    let i5 ← pure (Zig.trunc 9 p2)
    let i6 ← pure (#v[i3, i4, i5] : Vector (BitVec 9) 3)
    let i7 ← pure (⟨i6⟩ : Zig.Vec (BitVec 9) 3)
    let i8 ← pure (← get).v
    let i9 ← pure i8
    let _i10 ← (letI : Zig.Enc (Zig.Vec (BitVec 9) 3) := @Zig.Vec.stridedEnc (BitVec 9) (Zig.intEncExt .little false 9) 3 16; Zig.store (α := Zig.Vec (BitVec 9) 3) 16 i9 i7)
    let i11 ← pure (i8)
    let i12 ← pure (i11)
    let i13 ← pure i12
    let i14 ← pure (i13)
    let i15 ← Zig.callM (word__anon_8170383b5b43 i14)
    pure (.ret i15)) : Zig.MM u9ImageLocals u9ImageExit).run' { (default : u9ImageLocals) with v := s8 }
  Zig.free s8
  match e with
  | .ret v => pure v

attribute [zig_run] u9Image

end StridedMem