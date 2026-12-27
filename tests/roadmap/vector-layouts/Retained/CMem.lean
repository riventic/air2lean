-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_c","build_mode":"Debug","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace CMem

structure Field where
  tag : BitVec 8
  v : Zig.Vec (BitVec 16) 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Field :=
  Zig.Enc.record 8 2 (fun (v : Field) => (v.tag, v.v)) (fun t => ({ tag := t.1, v := t.2 } : Field)) (Zig.Enc.Parts.cons 6 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (@Zig.Vec.stridedEnc (BitVec 16) ((inferInstance : Zig.Enc (BitVec 16))) 3 2)))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure word__anon_9041c22103c3Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_9041c22103c3Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42
  | br50
  | br58

def word__anon_9041c22103c3 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
              | .br42 => (do
                match ← ((do
                  let i51 ← pure ((← get).r)
                  let i52 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (6 : BitVec 64)))
                  let i53 ← Zig.intCast false false 64 i52 (safe := false)
                  let i54 ← pure (Zig.shl i53 (48 : BitVec 6))
                  let i55 ← pure (i51 ||| i54)
                  let _i56 ← modify (fun s => { s with r := i55 })
                  pure .br50) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
                | .br50 => (do
                  match ← ((do
                    let i59 ← pure ((← get).r)
                    let i60 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (7 : BitVec 64)))
                    let i61 ← Zig.intCast false false 64 i60 (safe := false)
                    let i62 ← pure (Zig.shl i61 (56 : BitVec 6))
                    let i63 ← pure (i59 ||| i62)
                    let _i64 ← modify (fun s => { s with r := i63 })
                    pure .br58) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit) with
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
    | e => pure e) : Zig.MM word__anon_9041c22103c3Locals word__anon_9041c22103c3Exit).run' (default : word__anon_9041c22103c3Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_9041c22103c3

structure bool5PairLocals where
  lanes : Zig.Ptr
  negated : Zig.Ptr
  v : Zig.Ptr
  deriving Inhabited

inductive bool5PairExit where
  | ret (v : BitVec 64)
  | br5
  | br15
  | br26
  | br37
  | br48

def bool5Pair (p0 : BitVec 8) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 5 1
  let s3 ← Zig.allocStack 5 1
  let s63 ← Zig.allocStack 10 1
  let e ← ((do
    let i1 ← pure (← get).lanes
    let _i2 ← (letI : Zig.Enc (Vector (Bool) 5) := Zig.Enc.vectorWith 5 (Zig.boolEncLoose); Zig.storeUndef (Vector (Bool) 5) 1 i1)
    let i3 ← pure (← get).negated
    let _i4 ← (letI : Zig.Enc (Vector (Bool) 5) := Zig.Enc.vectorWith 5 (Zig.boolEncLoose); Zig.storeUndef (Vector (Bool) 5) 1 i3)
    match ← ((do
      let i6 ← pure i1
      let i7 ← pure (p0 &&& (1 : BitVec 8))
      let i8 ← pure (i7 == (1 : BitVec 8))
      let _i9 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i6 i8)
      let i10 ← pure i3
      let i11 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i1.elem 1 (0 : BitVec 64))))
      let i12 ← pure (!i11)
      let _i13 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i10 i12)
      pure .br5) : Zig.MM bool5PairLocals bool5PairExit) with
    | .br5 => (do
      match ← ((do
        let i16 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (1 : BitVec 64)))
        let i17 ← pure (Zig.shr false p0 (1 : BitVec 3))
        let i18 ← pure (i17 &&& (1 : BitVec 8))
        let i19 ← pure (i18 == (1 : BitVec 8))
        let _i20 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i16 i19)
        let i21 ← Zig.callM (Zig.ptrProject i3 (·.elem 1 (1 : BitVec 64)))
        let i22 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i1.elem 1 (1 : BitVec 64))))
        let i23 ← pure (!i22)
        let _i24 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i21 i23)
        pure .br15) : Zig.MM bool5PairLocals bool5PairExit) with
      | .br15 => (do
        match ← ((do
          let i27 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
          let i28 ← pure (Zig.shr false p0 (2 : BitVec 3))
          let i29 ← pure (i28 &&& (1 : BitVec 8))
          let i30 ← pure (i29 == (1 : BitVec 8))
          let _i31 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i27 i30)
          let i32 ← Zig.callM (Zig.ptrProject i3 (·.elem 1 (2 : BitVec 64)))
          let i33 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i1.elem 1 (2 : BitVec 64))))
          let i34 ← pure (!i33)
          let _i35 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i32 i34)
          pure .br26) : Zig.MM bool5PairLocals bool5PairExit) with
        | .br26 => (do
          match ← ((do
            let i38 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (3 : BitVec 64)))
            let i39 ← pure (Zig.shr false p0 (3 : BitVec 3))
            let i40 ← pure (i39 &&& (1 : BitVec 8))
            let i41 ← pure (i40 == (1 : BitVec 8))
            let _i42 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i38 i41)
            let i43 ← Zig.callM (Zig.ptrProject i3 (·.elem 1 (3 : BitVec 64)))
            let i44 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i1.elem 1 (3 : BitVec 64))))
            let i45 ← pure (!i44)
            let _i46 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i43 i45)
            pure .br37) : Zig.MM bool5PairLocals bool5PairExit) with
          | .br37 => (do
            match ← ((do
              let i49 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (4 : BitVec 64)))
              let i50 ← pure (Zig.shr false p0 (4 : BitVec 3))
              let i51 ← pure (i50 &&& (1 : BitVec 8))
              let i52 ← pure (i51 == (1 : BitVec 8))
              let _i53 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i49 i52)
              let i54 ← Zig.callM (Zig.ptrProject i3 (·.elem 1 (4 : BitVec 64)))
              let i55 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i1.elem 1 (4 : BitVec 64))))
              let i56 ← pure (!i55)
              let _i57 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i54 i56)
              pure .br48) : Zig.MM bool5PairLocals bool5PairExit) with
            | .br48 => (do
              let i59 ← (letI : Zig.Enc (Vector (Bool) 5) := Zig.Enc.vectorWith 5 (Zig.boolEncLoose); Zig.load (Vector (Bool) 5) 1 i1)
              let i60 ← pure (⟨i59⟩ : Zig.Vec (Bool) 5)
              let i61 ← (letI : Zig.Enc (Vector (Bool) 5) := Zig.Enc.vectorWith 5 (Zig.boolEncLoose); Zig.load (Vector (Bool) 5) 1 i3)
              let i62 ← pure (⟨i61⟩ : Zig.Vec (Bool) 5)
              let i63 ← pure (← get).v
              let i64 ← pure i63
              let _i65 ← (letI : Zig.Enc (Zig.Vec (Bool) 5) := @Zig.Vec.stridedEnc Bool (inferInstance : Zig.Enc Bool) 5 1; Zig.store (α := Zig.Vec (Bool) 5) 1 i64 i60)
              let i66 ← Zig.callM (Zig.ptrProject i63 (·.elem 5 (1 : BitVec 64)))
              let _i67 ← (letI : Zig.Enc (Zig.Vec (Bool) 5) := @Zig.Vec.stridedEnc Bool (inferInstance : Zig.Enc Bool) 5 1; Zig.store (α := Zig.Vec (Bool) 5) 1 i66 i62)
              let i68 ← pure (i63)
              let i69 ← pure (i68)
              let i70 ← Zig.callM (Zig.ptrProject i69 (·.elem 1 (2 : BitVec 64)))
              let i71 ← pure (i70)
              let i72 ← Zig.callM (word__anon_9041c22103c3 i71)
              pure (.ret i72))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM bool5PairLocals bool5PairExit).run' { (default : bool5PairLocals) with lanes := s1, negated := s3, v := s63 }
  Zig.free s63
  Zig.free s3
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bool5Pair

structure boolLoadLocals where
  buf : Zig.Ptr
  local69 : Zig.Ptr
  r : BitVec 8
  deriving Inhabited

inductive boolLoadExit where
  | ret (v : BitVec 8)
  | br3
  | br9
  | br16
  | br23
  | br30
  | br37
  | br44
  | br51
  | br74
  | br82
  | br91
  | br100
  | br109
  | br118
  | br127
  | br136

def boolLoad (p0 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 8 1
  let s69 ← Zig.allocStack 8 1
  let e ← ((do
    let i1 ← pure (← get).buf
    let _i2 ← Zig.storeUndef (Vector (BitVec 8) 8) 1 i1
    match ← ((do
      let i4 ← pure i1
      let i5 ← pure (p0 &&& (1 : BitVec 64))
      let i6 ← pure (Zig.trunc 8 i5)
      let _i7 ← Zig.store (α := BitVec 8) 1 i4 i6
      pure .br3) : Zig.MM boolLoadLocals boolLoadExit) with
    | .br3 => (do
      match ← ((do
        let i10 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (1 : BitVec 64)))
        let i11 ← pure (Zig.shr false p0 (8 : BitVec 6))
        let i12 ← pure (i11 &&& (1 : BitVec 64))
        let i13 ← pure (Zig.trunc 8 i12)
        let _i14 ← Zig.store (α := BitVec 8) 1 i10 i13
        pure .br9) : Zig.MM boolLoadLocals boolLoadExit) with
      | .br9 => (do
        match ← ((do
          let i17 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
          let i18 ← pure (Zig.shr false p0 (16 : BitVec 6))
          let i19 ← pure (i18 &&& (1 : BitVec 64))
          let i20 ← pure (Zig.trunc 8 i19)
          let _i21 ← Zig.store (α := BitVec 8) 1 i17 i20
          pure .br16) : Zig.MM boolLoadLocals boolLoadExit) with
        | .br16 => (do
          match ← ((do
            let i24 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (3 : BitVec 64)))
            let i25 ← pure (Zig.shr false p0 (24 : BitVec 6))
            let i26 ← pure (i25 &&& (1 : BitVec 64))
            let i27 ← pure (Zig.trunc 8 i26)
            let _i28 ← Zig.store (α := BitVec 8) 1 i24 i27
            pure .br23) : Zig.MM boolLoadLocals boolLoadExit) with
          | .br23 => (do
            match ← ((do
              let i31 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (4 : BitVec 64)))
              let i32 ← pure (Zig.shr false p0 (32 : BitVec 6))
              let i33 ← pure (i32 &&& (1 : BitVec 64))
              let i34 ← pure (Zig.trunc 8 i33)
              let _i35 ← Zig.store (α := BitVec 8) 1 i31 i34
              pure .br30) : Zig.MM boolLoadLocals boolLoadExit) with
            | .br30 => (do
              match ← ((do
                let i38 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (5 : BitVec 64)))
                let i39 ← pure (Zig.shr false p0 (40 : BitVec 6))
                let i40 ← pure (i39 &&& (1 : BitVec 64))
                let i41 ← pure (Zig.trunc 8 i40)
                let _i42 ← Zig.store (α := BitVec 8) 1 i38 i41
                pure .br37) : Zig.MM boolLoadLocals boolLoadExit) with
              | .br37 => (do
                match ← ((do
                  let i45 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (6 : BitVec 64)))
                  let i46 ← pure (Zig.shr false p0 (48 : BitVec 6))
                  let i47 ← pure (i46 &&& (1 : BitVec 64))
                  let i48 ← pure (Zig.trunc 8 i47)
                  let _i49 ← Zig.store (α := BitVec 8) 1 i45 i48
                  pure .br44) : Zig.MM boolLoadLocals boolLoadExit) with
                | .br44 => (do
                  match ← ((do
                    let i52 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (7 : BitVec 64)))
                    let i53 ← pure (Zig.shr false p0 (56 : BitVec 6))
                    let i54 ← pure (i53 &&& (1 : BitVec 64))
                    let i55 ← pure (Zig.trunc 8 i54)
                    let _i56 ← Zig.store (α := BitVec 8) 1 i52 i55
                    pure .br51) : Zig.MM boolLoadLocals boolLoadExit) with
                  | .br51 => (do
                    let i58 ← pure (i1)
                    let i59 ← Zig.callM ((letI : Zig.Enc (Zig.Vec (Bool) 8) := @Zig.Vec.stridedEnc Bool (inferInstance : Zig.Enc Bool) 8 1; Zig.load (Zig.Vec (Bool) 8) 1 (i58.elem 8 (0 : BitVec 64))))
                    let i60 ← Zig.callR (Zig.vindex i59.lanes (0 : BitVec 64))
                    let i61 ← Zig.callR (Zig.vindex i59.lanes (1 : BitVec 64))
                    let i62 ← Zig.callR (Zig.vindex i59.lanes (2 : BitVec 64))
                    let i63 ← Zig.callR (Zig.vindex i59.lanes (3 : BitVec 64))
                    let i64 ← Zig.callR (Zig.vindex i59.lanes (4 : BitVec 64))
                    let i65 ← Zig.callR (Zig.vindex i59.lanes (5 : BitVec 64))
                    let i66 ← Zig.callR (Zig.vindex i59.lanes (6 : BitVec 64))
                    let i67 ← Zig.callR (Zig.vindex i59.lanes (7 : BitVec 64))
                    let i68 ← pure (#v[i60, i61, i62, i63, i64, i65, i66, i67] : Vector (Bool) 8)
                    let i69 ← pure (← get).local69
                    let _i70 ← (letI : Zig.Enc (Vector (Bool) 8) := Zig.Enc.vectorWith 8 (Zig.boolEncLoose); Zig.store (α := Vector (Bool) 8) 1 i69 i68)
                    let i71 ← pure (i69)
                    let _i73 ← modify (fun s => { s with r := (0 : BitVec 8) })
                    match ← ((do
                      let i75 ← pure ((← get).r)
                      let i76 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (0 : BitVec 64))))
                      let i77 ← pure (if i76 then 1 else 0 : BitVec 1)
                      let i78 ← Zig.intCast false false 8 i77 (safe := false)
                      let i79 ← pure (i75 ||| i78)
                      let _i80 ← modify (fun s => { s with r := i79 })
                      pure .br74) : Zig.MM boolLoadLocals boolLoadExit) with
                    | .br74 => (do
                      match ← ((do
                        let i83 ← pure ((← get).r)
                        let i84 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (1 : BitVec 64))))
                        let i85 ← pure (if i84 then 1 else 0 : BitVec 1)
                        let i86 ← Zig.intCast false false 8 i85 (safe := false)
                        let i87 ← pure (Zig.shl i86 (1 : BitVec 3))
                        let i88 ← pure (i83 ||| i87)
                        let _i89 ← modify (fun s => { s with r := i88 })
                        pure .br82) : Zig.MM boolLoadLocals boolLoadExit) with
                      | .br82 => (do
                        match ← ((do
                          let i92 ← pure ((← get).r)
                          let i93 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (2 : BitVec 64))))
                          let i94 ← pure (if i93 then 1 else 0 : BitVec 1)
                          let i95 ← Zig.intCast false false 8 i94 (safe := false)
                          let i96 ← pure (Zig.shl i95 (2 : BitVec 3))
                          let i97 ← pure (i92 ||| i96)
                          let _i98 ← modify (fun s => { s with r := i97 })
                          pure .br91) : Zig.MM boolLoadLocals boolLoadExit) with
                        | .br91 => (do
                          match ← ((do
                            let i101 ← pure ((← get).r)
                            let i102 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (3 : BitVec 64))))
                            let i103 ← pure (if i102 then 1 else 0 : BitVec 1)
                            let i104 ← Zig.intCast false false 8 i103 (safe := false)
                            let i105 ← pure (Zig.shl i104 (3 : BitVec 3))
                            let i106 ← pure (i101 ||| i105)
                            let _i107 ← modify (fun s => { s with r := i106 })
                            pure .br100) : Zig.MM boolLoadLocals boolLoadExit) with
                          | .br100 => (do
                            match ← ((do
                              let i110 ← pure ((← get).r)
                              let i111 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (4 : BitVec 64))))
                              let i112 ← pure (if i111 then 1 else 0 : BitVec 1)
                              let i113 ← Zig.intCast false false 8 i112 (safe := false)
                              let i114 ← pure (Zig.shl i113 (4 : BitVec 3))
                              let i115 ← pure (i110 ||| i114)
                              let _i116 ← modify (fun s => { s with r := i115 })
                              pure .br109) : Zig.MM boolLoadLocals boolLoadExit) with
                            | .br109 => (do
                              match ← ((do
                                let i119 ← pure ((← get).r)
                                let i120 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (5 : BitVec 64))))
                                let i121 ← pure (if i120 then 1 else 0 : BitVec 1)
                                let i122 ← Zig.intCast false false 8 i121 (safe := false)
                                let i123 ← pure (Zig.shl i122 (5 : BitVec 3))
                                let i124 ← pure (i119 ||| i123)
                                let _i125 ← modify (fun s => { s with r := i124 })
                                pure .br118) : Zig.MM boolLoadLocals boolLoadExit) with
                              | .br118 => (do
                                match ← ((do
                                  let i128 ← pure ((← get).r)
                                  let i129 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (6 : BitVec 64))))
                                  let i130 ← pure (if i129 then 1 else 0 : BitVec 1)
                                  let i131 ← Zig.intCast false false 8 i130 (safe := false)
                                  let i132 ← pure (Zig.shl i131 (6 : BitVec 3))
                                  let i133 ← pure (i128 ||| i132)
                                  let _i134 ← modify (fun s => { s with r := i133 })
                                  pure .br127) : Zig.MM boolLoadLocals boolLoadExit) with
                                | .br127 => (do
                                  match ← ((do
                                    let i137 ← pure ((← get).r)
                                    let i138 ← Zig.callM ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 (i71.elem 1 (7 : BitVec 64))))
                                    let i139 ← pure (if i138 then 1 else 0 : BitVec 1)
                                    let i140 ← Zig.intCast false false 8 i139 (safe := false)
                                    let i141 ← pure (Zig.shl i140 (7 : BitVec 3))
                                    let i142 ← pure (i137 ||| i141)
                                    let _i143 ← modify (fun s => { s with r := i142 })
                                    pure .br136) : Zig.MM boolLoadLocals boolLoadExit) with
                                  | .br136 => (do
                                    let i145 ← pure ((← get).r)
                                    pure (.ret i145))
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
    | e => pure e) : Zig.MM boolLoadLocals boolLoadExit).run' { (default : boolLoadLocals) with buf := s1, local69 := s69 }
  Zig.free s69
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] boolLoad

structure f64SecondLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f64SecondExit where
  | ret (v : BitVec 64)

def f64Second (p0 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let s7 ← Zig.allocStack 48 8
  let e ← ((do
    let i1 ← pure (Zig.Float.neg p0)
    let i2 ← pure (#v[(Zig.Float.ofBits (4607182418800017408 : BitVec 64) : Zig.F64), p0, i1] : Vector (Zig.F64) 3)
    let i3 ← pure (⟨i2⟩ : Zig.Vec (Zig.F64) 3)
    let i4 ← pure (Zig.Float.mul p0 (Zig.Float.ofBits (4611686018427387904 : BitVec 64) : Zig.F64))
    let i5 ← pure (#v[i4, (Zig.Float.ofBits (4602678819172646912 : BitVec 64) : Zig.F64), p0] : Vector (Zig.F64) 3)
    let i6 ← pure (⟨i5⟩ : Zig.Vec (Zig.F64) 3)
    let i7 ← pure (← get).v
    let i8 ← pure i7
    let _i9 ← (letI : Zig.Enc (Zig.Vec (Zig.F64) 3) := @Zig.Vec.stridedEnc (Zig.F64) ((inferInstance : Zig.Enc (Zig.F64))) 3 8; Zig.store (α := Zig.Vec (Zig.F64) 3) 8 i8 i3)
    let i10 ← Zig.callM (Zig.ptrProject i7 (·.elem 24 (1 : BitVec 64)))
    let _i11 ← (letI : Zig.Enc (Zig.Vec (Zig.F64) 3) := @Zig.Vec.stridedEnc (Zig.F64) ((inferInstance : Zig.Enc (Zig.F64))) 3 8; Zig.store (α := Zig.Vec (Zig.F64) 3) 8 i10 i6)
    let i12 ← pure (i7)
    let i13 ← pure (i12)
    let i14 ← Zig.callM (Zig.ptrProject i13 (·.elem 1 (24 : BitVec 64)))
    let i15 ← pure (i14)
    let i16 ← Zig.callM (word__anon_9041c22103c3 i15)
    pure (.ret i16)) : Zig.MM f64SecondLocals f64SecondExit).run' { (default : f64SecondLocals) with v := s7 }
  Zig.free s7
  match e with
  | .ret v => pure v

attribute [zig_run] f64Second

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
    let i11 ← Zig.callM (word__anon_9041c22103c3 i10)
    pure (.ret i11)) : Zig.MM f80ImageLocals f80ImageExit).run' { (default : f80ImageLocals) with v := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] f80Image

structure word__anon_847f55fd80feLocals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_847f55fd80feExit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26

def word__anon_847f55fd80fe (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_847f55fd80feLocals word__anon_847f55fd80feExit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_847f55fd80feLocals word__anon_847f55fd80feExit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_847f55fd80feLocals word__anon_847f55fd80feExit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_847f55fd80feLocals word__anon_847f55fd80feExit) with
          | .br26 => (do
            let i34 ← pure ((← get).r)
            pure (.ret i34))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_847f55fd80feLocals word__anon_847f55fd80feExit).run' (default : word__anon_847f55fd80feLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_847f55fd80fe

structure fieldsLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive fieldsExit where
  | ret (v : BitVec 64)

def fields (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s4 ← Zig.allocStack 8 2
  let e ← ((do
    let i2 ← pure (#v[p0, p1, (1 : BitVec 16)] : Vector (BitVec 16) 3)
    let i3 ← pure (⟨i2⟩ : Zig.Vec (BitVec 16) 3)
    let i4 ← pure (← get).s
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.add 6))
    let _i6 ← Zig.store (α := BitVec 8) 1 i5 (7 : BitVec 8)
    let i7 ← pure i4
    let _i8 ← (letI : Zig.Enc (Zig.Vec (BitVec 16) 3) := @Zig.Vec.stridedEnc (BitVec 16) ((inferInstance : Zig.Enc (BitVec 16))) 3 2; Zig.store (α := Zig.Vec (BitVec 16) 3) 2 i7 i3)
    let i9 ← pure (i4)
    let i10 ← pure (i9)
    let i11 ← pure i10
    let i12 ← pure (i11)
    let i13 ← Zig.callM (word__anon_847f55fd80fe i12)
    let i14 ← pure (i13 ||| (0 : BitVec 64))
    let i15 ← pure (i14 ||| (8796093022208 : BitVec 64))
    pure (.ret i15)) : Zig.MM fieldsLocals fieldsExit).run' { (default : fieldsLocals) with s := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] fields

structure u16LoadLocals where
  buf : Zig.Ptr
  local44 : Zig.Ptr
  deriving Inhabited

inductive u16LoadExit where
  | ret (v : BitVec 16)
  | br3
  | br8
  | br14
  | br20
  | br26
  | br32

def u16Load (p0 : BitVec 64) : Zig.MemM (BitVec 16) := do
  let s1 ← Zig.allocStack 6 2
  let s44 ← Zig.allocStack 6 2
  let e ← ((do
    let i1 ← pure (← get).buf
    let _i2 ← Zig.storeUndef (Vector (BitVec 8) 6) 2 i1
    match ← ((do
      let i4 ← pure i1
      let i5 ← pure (Zig.trunc 8 p0)
      let _i6 ← Zig.store (α := BitVec 8) 2 i4 i5
      pure .br3) : Zig.MM u16LoadLocals u16LoadExit) with
    | .br3 => (do
      match ← ((do
        let i9 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (1 : BitVec 64)))
        let i10 ← pure (Zig.shr false p0 (8 : BitVec 6))
        let i11 ← pure (Zig.trunc 8 i10)
        let _i12 ← Zig.store (α := BitVec 8) 1 i9 i11
        pure .br8) : Zig.MM u16LoadLocals u16LoadExit) with
      | .br8 => (do
        match ← ((do
          let i15 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
          let i16 ← pure (Zig.shr false p0 (16 : BitVec 6))
          let i17 ← pure (Zig.trunc 8 i16)
          let _i18 ← Zig.store (α := BitVec 8) 2 i15 i17
          pure .br14) : Zig.MM u16LoadLocals u16LoadExit) with
        | .br14 => (do
          match ← ((do
            let i21 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (3 : BitVec 64)))
            let i22 ← pure (Zig.shr false p0 (24 : BitVec 6))
            let i23 ← pure (Zig.trunc 8 i22)
            let _i24 ← Zig.store (α := BitVec 8) 1 i21 i23
            pure .br20) : Zig.MM u16LoadLocals u16LoadExit) with
          | .br20 => (do
            match ← ((do
              let i27 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (4 : BitVec 64)))
              let i28 ← pure (Zig.shr false p0 (32 : BitVec 6))
              let i29 ← pure (Zig.trunc 8 i28)
              let _i30 ← Zig.store (α := BitVec 8) 2 i27 i29
              pure .br26) : Zig.MM u16LoadLocals u16LoadExit) with
            | .br26 => (do
              match ← ((do
                let i33 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (5 : BitVec 64)))
                let i34 ← pure (Zig.shr false p0 (40 : BitVec 6))
                let i35 ← pure (Zig.trunc 8 i34)
                let _i36 ← Zig.store (α := BitVec 8) 1 i33 i35
                pure .br32) : Zig.MM u16LoadLocals u16LoadExit) with
              | .br32 => (do
                let i38 ← pure (i1)
                let i39 ← Zig.callM ((letI : Zig.Enc (Zig.Vec (BitVec 16) 3) := @Zig.Vec.stridedEnc (BitVec 16) ((inferInstance : Zig.Enc (BitVec 16))) 3 2; Zig.load (Zig.Vec (BitVec 16) 3) 2 (i38.elem 6 (0 : BitVec 64))))
                let i40 ← Zig.callR (Zig.vindex i39.lanes (0 : BitVec 64))
                let i41 ← Zig.callR (Zig.vindex i39.lanes (1 : BitVec 64))
                let i42 ← Zig.callR (Zig.vindex i39.lanes (2 : BitVec 64))
                let i43 ← pure (#v[i40, i41, i42] : Vector (BitVec 16) 3)
                let i44 ← pure (← get).local44
                let _i45 ← Zig.store (α := Vector (BitVec 16) 3) 2 i44 i43
                let i46 ← pure (i44)
                let i47 ← Zig.callM (Zig.load (BitVec 16) 2 (i46.elem 2 (0 : BitVec 64)))
                let i48 ← Zig.callM (Zig.load (BitVec 16) 2 (i46.elem 2 (1 : BitVec 64)))
                let i49 ← pure (i47 ^^^ i48)
                let i50 ← Zig.callM (Zig.load (BitVec 16) 2 (i46.elem 2 (2 : BitVec 64)))
                let i51 ← pure (Zig.addWrap i49 i50)
                pure (.ret i51))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM u16LoadLocals u16LoadExit).run' { (default : u16LoadLocals) with buf := s1, local44 := s44 }
  Zig.free s44
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u16Load

structure u32SecondLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u32SecondExit where
  | ret (v : BitVec 64)

def u32Second (p0 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s9 ← Zig.allocStack 24 4
  let e ← ((do
    let i1 ← pure (Zig.addWrap p0 (1 : BitVec 32))
    let i2 ← pure (Zig.addWrap p0 (2 : BitVec 32))
    let i3 ← pure (#v[p0, i1, i2] : Vector (BitVec 32) 3)
    let i4 ← pure (⟨i3⟩ : Zig.Vec (BitVec 32) 3)
    let i5 ← pure (p0 ^^^ (4294967295 : BitVec 32))
    let i6 ← pure (Zig.shr false p0 (3 : BitVec 5))
    let i7 ← pure (#v[i5, i6, (7 : BitVec 32)] : Vector (BitVec 32) 3)
    let i8 ← pure (⟨i7⟩ : Zig.Vec (BitVec 32) 3)
    let i9 ← pure (← get).v
    let i10 ← pure i9
    let _i11 ← (letI : Zig.Enc (Zig.Vec (BitVec 32) 3) := @Zig.Vec.stridedEnc (BitVec 32) ((inferInstance : Zig.Enc (BitVec 32))) 3 4; Zig.store (α := Zig.Vec (BitVec 32) 3) 4 i10 i4)
    let i12 ← Zig.callM (Zig.ptrProject i9 (·.elem 12 (1 : BitVec 64)))
    let _i13 ← (letI : Zig.Enc (Zig.Vec (BitVec 32) 3) := @Zig.Vec.stridedEnc (BitVec 32) ((inferInstance : Zig.Enc (BitVec 32))) 3 4; Zig.store (α := Zig.Vec (BitVec 32) 3) 4 i12 i8)
    let i14 ← pure (i9)
    let i15 ← pure (i14)
    let i16 ← Zig.callM (Zig.ptrProject i15 (·.elem 1 (16 : BitVec 64)))
    let i17 ← pure (i16)
    let i18 ← Zig.callM (word__anon_9041c22103c3 i17)
    pure (.ret i18)) : Zig.MM u32SecondLocals u32SecondExit).run' { (default : u32SecondLocals) with v := s9 }
  Zig.free s9
  match e with
  | .ret v => pure v

attribute [zig_run] u32Second

structure word__anon_4546f0bd92a3Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_4546f0bd92a3Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42

def word__anon_4546f0bd92a3 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_4546f0bd92a3Locals word__anon_4546f0bd92a3Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_4546f0bd92a3Locals word__anon_4546f0bd92a3Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_4546f0bd92a3Locals word__anon_4546f0bd92a3Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_4546f0bd92a3Locals word__anon_4546f0bd92a3Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_4546f0bd92a3Locals word__anon_4546f0bd92a3Exit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_4546f0bd92a3Locals word__anon_4546f0bd92a3Exit) with
              | .br42 => (do
                let i50 ← pure ((← get).r)
                pure (.ret i50))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_4546f0bd92a3Locals word__anon_4546f0bd92a3Exit).run' (default : word__anon_4546f0bd92a3Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_4546f0bd92a3

structure u8PairLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u8PairExit where
  | ret (v : BitVec 64)

def u8Pair (p0 : BitVec 8) (p1 : BitVec 8) : Zig.MemM (BitVec 64) := do
  let s7 ← Zig.allocStack 6 1
  let e ← ((do
    let i2 ← pure (p0 ^^^ p1)
    let i3 ← pure (#v[p0, p1, i2] : Vector (BitVec 8) 3)
    let i4 ← pure (⟨i3⟩ : Zig.Vec (BitVec 8) 3)
    let i5 ← pure (#v[p1, (1 : BitVec 8), p0] : Vector (BitVec 8) 3)
    let i6 ← pure (⟨i5⟩ : Zig.Vec (BitVec 8) 3)
    let i7 ← pure (← get).v
    let i8 ← pure i7
    let _i9 ← (letI : Zig.Enc (Zig.Vec (BitVec 8) 3) := @Zig.Vec.stridedEnc (BitVec 8) ((inferInstance : Zig.Enc (BitVec 8))) 3 1; Zig.store (α := Zig.Vec (BitVec 8) 3) 1 i8 i4)
    let i10 ← Zig.callM (Zig.ptrProject i7 (·.elem 3 (1 : BitVec 64)))
    let _i11 ← (letI : Zig.Enc (Zig.Vec (BitVec 8) 3) := @Zig.Vec.stridedEnc (BitVec 8) ((inferInstance : Zig.Enc (BitVec 8))) 3 1; Zig.store (α := Zig.Vec (BitVec 8) 3) 1 i10 i6)
    let i12 ← pure (i7)
    let i13 ← Zig.callM (word__anon_4546f0bd92a3 i12)
    pure (.ret i13)) : Zig.MM u8PairLocals u8PairExit).run' { (default : u8PairLocals) with v := s7 }
  Zig.free s7
  match e with
  | .ret v => pure v

attribute [zig_run] u8Pair

end CMem