-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"lime1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["bulk_memory_opt","call_indirect_overlong","extended_const","multivalue","mutable_globals","nontrapping_fptoint","sign_ext"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":32,"schema":12,"target_triple":"wasm32-freestanding-none","zig_version":"0.15.2"}}
import ZigLean


namespace PointerWidth.Vectors.V0_15_2.Wasm32

open scoped Zig.Wasm32

structure Tagged where
  n : BitVec 32
  v : Zig.Vec (BitVec 16) 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Tagged :=
  Zig.Enc.record 16 8 (fun (v : Tagged) => (v.n, v.v)) (fun t => ({ n := t.1, v := t.2 } : Tagged)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Zig.Vec (BitVec 16) 3))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure word__anon_9d9a39facf65Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_9d9a39facf65Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26

def word__anon_9d9a39facf65 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemOf 1 (0 : BitVec 32)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_9d9a39facf65Locals word__anon_9d9a39facf65Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemOf 1 (1 : BitVec 32)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_9d9a39facf65Locals word__anon_9d9a39facf65Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemOf 1 (2 : BitVec 32)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_9d9a39facf65Locals word__anon_9d9a39facf65Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemOf 1 (3 : BitVec 32)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_9d9a39facf65Locals word__anon_9d9a39facf65Exit) with
          | .br26 => (do
            let i34 ← pure ((← get).r)
            pure (.ret i34))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_9d9a39facf65Locals word__anon_9d9a39facf65Exit).run' (default : word__anon_9d9a39facf65Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_9d9a39facf65

structure afterUsizeLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive afterUsizeExit where
  | ret (v : BitVec 64)
  | br19

def afterUsize (p0 : BitVec 32) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 8
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let _i4 ← Zig.store (α := BitVec 32) 4 i3 p0
    let i5 ← pure i2
    let i6 ← pure i5
    let _i7 ← Zig.store (α := BitVec 16) 2 i6 p1
    let i8 ← Zig.callM (Zig.ptrProject i5 (·.elemOf 2 (1 : BitVec 32)))
    let i9 ← pure (Zig.addWrap p1 (1 : BitVec 16))
    let _i10 ← Zig.store (α := BitVec 16) 2 i8 i9
    let i11 ← Zig.callM (Zig.ptrProject i5 (·.elemOf 2 (2 : BitVec 32)))
    let i12 ← pure (Zig.addWrap p1 (2 : BitVec 16))
    let _i13 ← Zig.store (α := BitVec 16) 2 i11 i12
    let i14 ← pure (i2)
    let i15 ← pure (i14)
    let i16 ← pure i15
    let i17 ← pure (i16)
    let i18 ← pure (Zig.le false (4 : BitVec 32) (16 : BitVec 32))
    match ← ((do
      if i18 then (do
        pure .br19)
      else (do
        throw (.site afterUsizeLocals 22 .outOfBounds))) : Zig.MM afterUsizeLocals afterUsizeExit) with
    | .br19 => (do
      let i24 ← Zig.callM (word__anon_9d9a39facf65 i17)
      let i25 ← pure (i24 ||| (0 : BitVec 64))
      let i26 ← pure (i25 ||| (17592186044416 : BitVec 64))
      pure (.ret i26))
    | e => pure e) : Zig.MM afterUsizeLocals afterUsizeExit).run' { (default : afterUsizeLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] afterUsize

structure boolFlipLocals where
  buf : Zig.Ptr
  deriving Inhabited

inductive boolFlipExit where
  | ret (v : BitVec 16)

def boolFlip (p0 : BitVec 16) : Zig.MemM (BitVec 16) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).buf
    let i2 ← pure i1
    let i3 ← pure (Zig.trunc 8 p0)
    let _i4 ← Zig.store (α := BitVec 8) 2 i2 i3
    let i5 ← Zig.callM (Zig.ptrProject i1 (·.elemOf 1 (1 : BitVec 32)))
    let i6 ← pure (Zig.shr false p0 (8 : BitVec 4))
    let i7 ← pure (Zig.trunc 8 i6)
    let _i8 ← Zig.store (α := BitVec 8) 1 i5 i7
    let i9 ← pure (i1)
    let i10 ← pure i9
    let i11 ← pure i10
    let i12 ← Zig.loadLane (Bool) 2 2 3 i11
    let i13 ← pure (!i12)
    let _i14 ← Zig.storeLane (α := Bool) 2 2 3 i11 i13
    let i15 ← Zig.load (Vector (BitVec 8) 2) 2 i1
    let i16 ← Zig.callR (Zig.vindexOf i15 (0 : BitVec 32))
    let i17 ← Zig.intCast false false 16 i16 (safe := false)
    let i18 ← Zig.load (Vector (BitVec 8) 2) 2 i1
    let i19 ← Zig.callR (Zig.vindexOf i18 (1 : BitVec 32))
    let i20 ← Zig.intCast false false 16 i19 (safe := false)
    let i21 ← pure (Zig.shl i20 (8 : BitVec 4))
    let i22 ← pure (i17 ||| i21)
    pure (.ret i22)) : Zig.MM boolFlipLocals boolFlipExit).run' { (default : boolFlipLocals) with buf := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] boolFlip

structure f32LaneLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f32LaneExit where
  | ret (v : BitVec 32)
  | br16

def f32Lane (p0 : Zig.F32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 16 16
  let e ← ((do
    let i1 ← pure (← get).v
    let i2 ← pure i1
    let i3 ← pure i2
    let _i4 ← Zig.store (α := Zig.F32) 4 i3 (Zig.Float.ofBits (1065353216 : BitVec 32) : Zig.F32)
    let i5 ← Zig.callM (Zig.ptrProject i2 (·.elemOf 4 (1 : BitVec 32)))
    let i6 ← pure (Zig.Float.neg p0)
    let _i7 ← Zig.store (α := Zig.F32) 4 i5 i6
    let i8 ← Zig.callM (Zig.ptrProject i2 (·.elemOf 4 (2 : BitVec 32)))
    let i9 ← pure (Zig.Float.mul p0 (Zig.Float.ofBits (1073741824 : BitVec 32) : Zig.F32))
    let _i10 ← Zig.store (α := Zig.F32) 4 i8 i9
    let i11 ← pure (i1)
    let i12 ← pure (i11)
    let i13 ← Zig.callM (Zig.ptrProject i12 (·.elemOf 1 (8 : BitVec 32)))
    let i14 ← pure (i13)
    let i15 ← pure (Zig.le false (12 : BitVec 32) (16 : BitVec 32))
    match ← ((do
      if i15 then (do
        pure .br16)
      else (do
        throw (.site f32LaneLocals 19 .outOfBounds))) : Zig.MM f32LaneLocals f32LaneExit) with
    | .br16 => (do
      let i21 ← Zig.callM (word__anon_9d9a39facf65 i14)
      let i22 ← pure (Zig.trunc 32 i21)
      pure (.ret i22))
    | e => pure e) : Zig.MM f32LaneLocals f32LaneExit).run' { (default : f32LaneLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] f32Lane

structure isizeNegLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive isizeNegExit where
  | ret (v : BitVec 64)

def isizeNeg (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).v
    let i3 ← pure i2
    let i4 ← pure i3
    let _i5 ← Zig.store (α := BitVec 32) 4 i4 p0
    let i6 ← Zig.callM (Zig.ptrProject i3 (·.elemOf 4 (1 : BitVec 32)))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 p1
    let i8 ← Zig.load (Vector (Zig.Vec (BitVec 32) 2) 1) 8 i2
    let i9 ← Zig.callR (Zig.vindexOf i8 (0 : BitVec 32))
    let i10 ← pure (Zig.Vec.map2 Zig.subWrap ((⟨#v[(0 : BitVec 32), (0 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 2) i9)
    let i11 ← pure i2
    let _i12 ← Zig.store (α := Zig.Vec (BitVec 32) 2) 8 i11 i10
    let i13 ← Zig.load (Vector (Zig.Vec (BitVec 32) 2) 1) 8 i2
    let i14 ← Zig.callR (Zig.vindexOf i13 (0 : BitVec 32))
    let i15 ← pure (i14 : Zig.Vec (BitVec 32) 2).lanes
    let i16 ← Zig.callR (Zig.vindexOf i15 (1 : BitVec 32))
    let i17 ← Zig.intCast true true 64 i16 (safe := false)
    pure (.ret i17)) : Zig.MM isizeNegLocals isizeNegExit).run' { (default : isizeNegLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] isizeNeg

structure u24LoadLocals where
  buf : Zig.Ptr
  deriving Inhabited

inductive u24LoadExit where
  | ret (v : BitVec 32)
  | br3
  | br8
  | br14
  | br20
  | br26
  | br32

def u24Load (p0 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).buf
    let _i2 ← Zig.store (α := Vector (BitVec 8) 8) 8 i1 (#v[(0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 8)
    match ← ((do
      let i4 ← pure i1
      let i5 ← pure (Zig.trunc 8 p0)
      let _i6 ← Zig.store (α := BitVec 8) 8 i4 i5
      pure .br3) : Zig.MM u24LoadLocals u24LoadExit) with
    | .br3 => (do
      match ← ((do
        let i9 ← Zig.callM (Zig.ptrProject i1 (·.elemOf 1 (1 : BitVec 32)))
        let i10 ← pure (Zig.shr false p0 (8 : BitVec 6))
        let i11 ← pure (Zig.trunc 8 i10)
        let _i12 ← Zig.store (α := BitVec 8) 1 i9 i11
        pure .br8) : Zig.MM u24LoadLocals u24LoadExit) with
      | .br8 => (do
        match ← ((do
          let i15 ← Zig.callM (Zig.ptrProject i1 (·.elemOf 1 (2 : BitVec 32)))
          let i16 ← pure (Zig.shr false p0 (16 : BitVec 6))
          let i17 ← pure (Zig.trunc 8 i16)
          let _i18 ← Zig.store (α := BitVec 8) 2 i15 i17
          pure .br14) : Zig.MM u24LoadLocals u24LoadExit) with
        | .br14 => (do
          match ← ((do
            let i21 ← Zig.callM (Zig.ptrProject i1 (·.elemOf 1 (3 : BitVec 32)))
            let i22 ← pure (Zig.shr false p0 (24 : BitVec 6))
            let i23 ← pure (Zig.trunc 8 i22)
            let _i24 ← Zig.store (α := BitVec 8) 1 i21 i23
            pure .br20) : Zig.MM u24LoadLocals u24LoadExit) with
          | .br20 => (do
            match ← ((do
              let i27 ← Zig.callM (Zig.ptrProject i1 (·.elemOf 1 (4 : BitVec 32)))
              let i28 ← pure (Zig.shr false p0 (32 : BitVec 6))
              let i29 ← pure (Zig.trunc 8 i28)
              let _i30 ← Zig.store (α := BitVec 8) 4 i27 i29
              pure .br26) : Zig.MM u24LoadLocals u24LoadExit) with
            | .br26 => (do
              match ← ((do
                let i33 ← Zig.callM (Zig.ptrProject i1 (·.elemOf 1 (5 : BitVec 32)))
                let i34 ← pure (Zig.shr false p0 (40 : BitVec 6))
                let i35 ← pure (Zig.trunc 8 i34)
                let _i36 ← Zig.store (α := BitVec 8) 1 i33 i35
                pure .br32) : Zig.MM u24LoadLocals u24LoadExit) with
              | .br32 => (do
                let i38 ← Zig.callM (Zig.ptrProject i1 (·.elemOf 1 (6 : BitVec 32)))
                let _i39 ← Zig.store (α := BitVec 8) 2 i38 (90 : BitVec 8)
                let i40 ← pure (i1)
                let i41 ← Zig.callM (Zig.load (Zig.Vec (BitVec 24) 2) 8 (i40.elemOf 8 (0 : BitVec 32)))
                let i42 ← Zig.callR (Zig.vindexOf i41.lanes (0 : BitVec 32))
                let i43 ← Zig.callR (Zig.vindexOf i41.lanes (1 : BitVec 32))
                let i44 ← pure (#v[i42, i43] : Vector (BitVec 24) 2)
                let i45 ← Zig.callR (Zig.vindexOf i44 (0 : BitVec 32))
                let i46 ← Zig.callR (Zig.vindexOf i44 (1 : BitVec 32))
                let i47 ← pure (i45 ^^^ i46)
                let i48 ← Zig.intCast false false 32 i47 (safe := false)
                pure (.ret i48))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM u24LoadLocals u24LoadExit).run' { (default : u24LoadLocals) with buf := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u24Load

structure word__anon_bcf2f069ba21Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_bcf2f069ba21Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18

def word__anon_bcf2f069ba21 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemOf 1 (0 : BitVec 32)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_bcf2f069ba21Locals word__anon_bcf2f069ba21Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemOf 1 (1 : BitVec 32)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_bcf2f069ba21Locals word__anon_bcf2f069ba21Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemOf 1 (2 : BitVec 32)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_bcf2f069ba21Locals word__anon_bcf2f069ba21Exit) with
        | .br18 => (do
          let i26 ← pure ((← get).r)
          pure (.ret i26))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_bcf2f069ba21Locals word__anon_bcf2f069ba21Exit).run' (default : word__anon_bcf2f069ba21Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_bcf2f069ba21

structure u8x3PairLocals where
  arr : Zig.Ptr
  deriving Inhabited

inductive u8x3PairExit where
  | ret (v : BitVec 32)
  | br18

def u8x3Pair (p0 : BitVec 8) (p1 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let s2 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).arr
    let i3 ← pure i2
    let i4 ← pure ((Zig.Vec.splat p0 : Zig.Vec (BitVec 8) 3))
    let _i5 ← Zig.store (α := Zig.Vec (BitVec 8) 3) 4 i3 i4
    let i6 ← Zig.callM (Zig.ptrProject i2 (·.elemOf 4 (1 : BitVec 32)))
    let i7 ← pure i6
    let _i8 ← Zig.store (α := BitVec 8) 1 i7 p1
    let i9 ← Zig.callM (Zig.ptrProject i6 (·.elemOf 1 (1 : BitVec 32)))
    let _i10 ← Zig.store (α := BitVec 8) 1 i9 p0
    let i11 ← Zig.callM (Zig.ptrProject i6 (·.elemOf 1 (2 : BitVec 32)))
    let _i12 ← Zig.store (α := BitVec 8) 1 i11 p1
    let i13 ← pure (i2)
    let i14 ← pure (i13)
    let i15 ← Zig.callM (Zig.ptrProject i14 (·.elemOf 1 (4 : BitVec 32)))
    let i16 ← pure (i15)
    let i17 ← pure (Zig.le false (7 : BitVec 32) (8 : BitVec 32))
    match ← ((do
      if i17 then (do
        pure .br18)
      else (do
        throw (.site u8x3PairLocals 21 .outOfBounds))) : Zig.MM u8x3PairLocals u8x3PairExit) with
    | .br18 => (do
      let i23 ← Zig.callM (word__anon_bcf2f069ba21 i16)
      let i24 ← pure (Zig.trunc 32 i23)
      pure (.ret i24))
    | e => pure e) : Zig.MM u8x3PairLocals u8x3PairExit).run' { (default : u8x3PairLocals) with arr := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u8x3Pair

structure u9ImageLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9ImageExit where
  | ret (v : BitVec 64)
  | br19

def u9Image (p0 : BitVec 16) (p1 : BitVec 16) (p2 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s11 ← Zig.allocStack 4 4
  let e ← ((do
    let i3 ← pure (Zig.trunc 9 p0)
    let i4 ← pure (Zig.trunc 9 p1)
    let i5 ← pure (Zig.trunc 9 p2)
    let i6 ← pure (#v[i3, i4, i5] : Vector (BitVec 9) 3)
    let i7 ← Zig.callR (Zig.vindexOf i6 (0 : BitVec 32))
    let i8 ← Zig.callR (Zig.vindexOf i6 (1 : BitVec 32))
    let i9 ← Zig.callR (Zig.vindexOf i6 (2 : BitVec 32))
    let i10 ← pure ((⟨#v[i7, i8, i9]⟩ : Zig.Vec (BitVec 9) 3))
    let i11 ← pure (← get).v
    let i12 ← pure i11
    let _i13 ← Zig.store (α := Zig.Vec (BitVec 9) 3) 4 i12 i10
    let i14 ← pure (i11)
    let i15 ← pure (i14)
    let i16 ← pure i15
    let i17 ← pure (i16)
    let i18 ← pure (Zig.le false (3 : BitVec 32) (4 : BitVec 32))
    match ← ((do
      if i18 then (do
        pure .br19)
      else (do
        throw (.site u9ImageLocals 22 .outOfBounds))) : Zig.MM u9ImageLocals u9ImageExit) with
    | .br19 => (do
      let i24 ← Zig.callM (word__anon_bcf2f069ba21 i17)
      pure (.ret i24))
    | e => pure e) : Zig.MM u9ImageLocals u9ImageExit).run' { (default : u9ImageLocals) with v := s11 }
  Zig.free s11
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u9Image

structure u9PutLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9PutExit where
  | ret (v : BitVec 64)
  | br16

def u9Put (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let i3 ← pure i2
    let i4 ← pure (Zig.trunc 9 p0)
    let i5 ← pure ((Zig.Vec.splat i4 : Zig.Vec (BitVec 9) 3))
    let _i6 ← Zig.store (α := Zig.Vec (BitVec 9) 3) 4 i3 i5
    let i7 ← pure i2
    let i8 ← pure i7
    let i9 ← pure (Zig.trunc 9 p1)
    let _i10 ← Zig.storeLane (α := BitVec 9) 4 4 9 i8 i9
    let i11 ← pure (i2)
    let i12 ← pure (i11)
    let i13 ← pure i12
    let i14 ← pure (i13)
    let i15 ← pure (Zig.le false (3 : BitVec 32) (4 : BitVec 32))
    match ← ((do
      if i15 then (do
        pure .br16)
      else (do
        throw (.site u9PutLocals 19 .outOfBounds))) : Zig.MM u9PutLocals u9PutExit) with
    | .br16 => (do
      let i21 ← Zig.callM (word__anon_bcf2f069ba21 i14)
      pure (.ret i21))
    | e => pure e) : Zig.MM u9PutLocals u9PutExit).run' { (default : u9PutLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u9Put

structure usizeLanesLocals where
  local2 : Zig.Ptr
  v : Zig.Ptr
  deriving Inhabited

inductive usizeLanesExit where
  | ret (v : BitVec 64)
  | br20

def usizeLanes (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let s11 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).local2
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 32) 4 i3 p0
    let i5 ← Zig.callM (Zig.ptrProject i2 (·.elemOf 4 (1 : BitVec 32)))
    let _i6 ← Zig.store (α := BitVec 32) 4 i5 p1
    let i7 ← Zig.callM (Zig.ptrProject i2 (·.elemOf 4 (2 : BitVec 32)))
    let i8 ← pure (p0 ^^^ p1)
    let _i9 ← Zig.store (α := BitVec 32) 4 i7 i8
    let i10 ← pure (i2)
    let i11 ← pure (← get).v
    let i12 ← pure i11
    let i13 ← Zig.load (Zig.Vec (BitVec 32) 3) 16 i10
    let _i14 ← Zig.store (α := Zig.Vec (BitVec 32) 3) 16 i12 i13
    let i15 ← pure (i11)
    let i16 ← pure (i15)
    let i17 ← Zig.callM (Zig.ptrProject i16 (·.elemOf 1 (4 : BitVec 32)))
    let i18 ← pure (i17)
    let i19 ← pure (Zig.le false (8 : BitVec 32) (16 : BitVec 32))
    match ← ((do
      if i19 then (do
        pure .br20)
      else (do
        throw (.site usizeLanesLocals 23 .outOfBounds))) : Zig.MM usizeLanesLocals usizeLanesExit) with
    | .br20 => (do
      let i25 ← Zig.callM (word__anon_9d9a39facf65 i18)
      let i26 ← pure (i25 ||| (68719476736 : BitVec 64))
      pure (.ret i26))
    | e => pure e) : Zig.MM usizeLanesLocals usizeLanesExit).run' { (default : usizeLanesLocals) with local2 := s2, v := s11 }
  Zig.free s11
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] usizeLanes

end PointerWidth.Vectors.V0_15_2.Wasm32