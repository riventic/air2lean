-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace Sift

structure Job where
  due : BitVec 32
  id_air2lean1 : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Job :=
  Zig.Enc.record 8 4 (fun (v : Job) => (v.due, v.id_air2lean1)) (fun t => ({ due := t.1, id_air2lean1 := t.2 } : Job)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure downLocals where
  i : BitVec 64
  m : BitVec 64
  deriving Inhabited

inductive downExit where
  | ret
  | br26
  | br35
  | br22 (v : Bool)
  | br17
  | br57
  | br66
  | br53 (v : Bool)
  | br48
  | br7
  | br79
  | br91
  | br100
  | br109
  | br119
  | br9
  | rep8

def down.again8 : downExit → Bool
  | .rep8 => true
  | _ => false

def down.loop8 (i4 : Zig.Slice) : Zig.MM downLocals downExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← Zig.mul false (2 : BitVec 64) i10
    let i12 ← Zig.add false i11 (1 : BitVec 64)
    let i13 ← Zig.add false i12 (1 : BitVec 64)
    let i15 ← pure ((← get).i)
    let _i16 ← modify (fun s => { s with m := i15 })
    match ← ((do
      let i18 ← pure i4.len
      let i19 ← pure (i12)
      let i20 ← pure (i18)
      let i21 ← pure (Zig.lt false i19 i20)
      match ← ((do
        if i21 then (do
          let i24 ← pure i4.len
          let i25 ← pure (Zig.lt false i12 i24)
          match ← ((do
            if i25 then (do
              pure .br26)
            else (do
              throw (.site downLocals 29 .outOfBounds))) : Zig.MM downLocals downExit) with
          | .br26 => (do
            let i31 ← Zig.callM (Zig.checkIndex i4.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i12))
            let i32 ← pure ((← get).m)
            let i33 ← pure i4.len
            let i34 ← pure (Zig.lt false i32 i33)
            match ← ((do
              if i34 then (do
                pure .br35)
              else (do
                throw (.site downLocals 38 .outOfBounds))) : Zig.MM downLocals downExit) with
            | .br35 => (do
              let i40 ← Zig.callM (Zig.checkIndex i4.len i32 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i32))
              let i41 ← pure (Zig.lt false i31 i40)
              pure (.br22 i41))
            | e => pure e)
          | e => pure e)
        else (do
          pure (.br22 false))) : Zig.MM downLocals downExit) with
      | .br22 v22 => (do
        if v22 then (do
          let _i45 ← modify (fun s => { s with m := i12 })
          pure .br17)
        else (do
          pure .br17))
      | e => pure e) : Zig.MM downLocals downExit) with
    | .br17 => (do
      match ← ((do
        let i49 ← pure i4.len
        let i50 ← pure (i13)
        let i51 ← pure (i49)
        let i52 ← pure (Zig.lt false i50 i51)
        match ← ((do
          if i52 then (do
            let i55 ← pure i4.len
            let i56 ← pure (Zig.lt false i13 i55)
            match ← ((do
              if i56 then (do
                pure .br57)
              else (do
                throw (.site downLocals 60 .outOfBounds))) : Zig.MM downLocals downExit) with
            | .br57 => (do
              let i62 ← Zig.callM (Zig.checkIndex i4.len i13 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i13))
              let i63 ← pure ((← get).m)
              let i64 ← pure i4.len
              let i65 ← pure (Zig.lt false i63 i64)
              match ← ((do
                if i65 then (do
                  pure .br66)
                else (do
                  throw (.site downLocals 69 .outOfBounds))) : Zig.MM downLocals downExit) with
              | .br66 => (do
                let i71 ← Zig.callM (Zig.checkIndex i4.len i63 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i63))
                let i72 ← pure (Zig.lt false i62 i71)
                pure (.br53 i72))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br53 false))) : Zig.MM downLocals downExit) with
        | .br53 v53 => (do
          if v53 then (do
            let _i76 ← modify (fun s => { s with m := i13 })
            pure .br48)
          else (do
            pure .br48))
        | e => pure e) : Zig.MM downLocals downExit) with
      | .br48 => (do
        match ← ((do
          let i80 ← pure ((← get).m)
          let i81 ← pure ((← get).i)
          let i82 ← pure (i80)
          let i83 ← pure (i81)
          let i84 ← pure (i82 == i83)
          if i84 then (do
            pure .br7)
          else (do
            pure .br79)) : Zig.MM downLocals downExit) with
        | .br79 => (do
          let i88 ← pure ((← get).i)
          let i89 ← pure i4.len
          let i90 ← pure (Zig.lt false i88 i89)
          match ← ((do
            if i90 then (do
              pure .br91)
            else (do
              throw (.site downLocals 94 .outOfBounds))) : Zig.MM downLocals downExit) with
          | .br91 => (do
            let i96 ← Zig.callM (Zig.checkIndex i4.len i88 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i88))
            let i97 ← pure ((← get).i)
            let i98 ← pure i4.len
            let i99 ← pure (Zig.lt false i97 i98)
            match ← ((do
              if i99 then (do
                pure .br100)
              else (do
                throw (.site downLocals 103 .outOfBounds))) : Zig.MM downLocals downExit) with
            | .br100 => (do
              let i105 ← Zig.callM (Zig.checkIndex i4.len i97) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i97))
              let i106 ← pure ((← get).m)
              let i107 ← pure i4.len
              let i108 ← pure (Zig.lt false i106 i107)
              match ← ((do
                if i108 then (do
                  pure .br109)
                else (do
                  throw (.site downLocals 112 .outOfBounds))) : Zig.MM downLocals downExit) with
              | .br109 => (do
                let i114 ← Zig.callM (Zig.checkIndex i4.len i106 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i106))
                let _i115 ← Zig.store (α := BitVec 32) 4 i105 i114
                let i116 ← pure ((← get).m)
                let i117 ← pure i4.len
                let i118 ← pure (Zig.lt false i116 i117)
                match ← ((do
                  if i118 then (do
                    pure .br119)
                  else (do
                    throw (.site downLocals 122 .outOfBounds))) : Zig.MM downLocals downExit) with
                | .br119 => (do
                  let i124 ← Zig.callM (Zig.checkIndex i4.len i116) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i116))
                  let _i125 ← Zig.store (α := BitVec 32) 4 i124 i96
                  let i126 ← pure ((← get).m)
                  let _i127 ← modify (fun s => { s with i := i126 })
                  pure .br9)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM downLocals downExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def down (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (down.loop8 i4) down.again8) : Zig.MM downLocals downExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM downLocals downExit).run' (default : downLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] down.loop8 down

structure downLeastLocals where
  i : BitVec 64
  c : BitVec 64
  deriving Inhabited

inductive downLeastExit where
  | ret
  | br7
  | br15
  | br37
  | br46
  | br31 (v : Bool)
  | br24
  | br65
  | br74
  | br61
  | br87
  | br96
  | br105
  | br115
  | br9
  | rep8

def downLeast.again8 : downLeastExit → Bool
  | .rep8 => true
  | _ => false

def downLeast.loop8 (i4 : Zig.Slice) : Zig.MM downLeastLocals downLeastExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← Zig.mul false (2 : BitVec 64) i11
    let i13 ← Zig.add false i12 (1 : BitVec 64)
    let _i14 ← modify (fun s => { s with c := i13 })
    match ← ((do
      let i16 ← pure ((← get).c)
      let i17 ← pure i4.len
      let i18 ← pure (i16)
      let i19 ← pure (i17)
      let i20 ← pure (Zig.ge false i18 i19)
      if i20 then (do
        pure .br7)
      else (do
        pure .br15)) : Zig.MM downLeastLocals downLeastExit) with
    | .br15 => (do
      match ← ((do
        let i25 ← pure ((← get).c)
        let i26 ← Zig.add false i25 (1 : BitVec 64)
        let i27 ← pure i4.len
        let i28 ← pure (i26)
        let i29 ← pure (i27)
        let i30 ← pure (Zig.lt false i28 i29)
        match ← ((do
          if i30 then (do
            let i33 ← pure ((← get).c)
            let i34 ← Zig.add false i33 (1 : BitVec 64)
            let i35 ← pure i4.len
            let i36 ← pure (Zig.lt false i34 i35)
            match ← ((do
              if i36 then (do
                pure .br37)
              else (do
                throw (.site downLeastLocals 40 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
            | .br37 => (do
              let i42 ← Zig.callM (Zig.checkIndex i4.len i34 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i34))
              let i43 ← pure ((← get).c)
              let i44 ← pure i4.len
              let i45 ← pure (Zig.lt false i43 i44)
              match ← ((do
                if i45 then (do
                  pure .br46)
                else (do
                  throw (.site downLeastLocals 49 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
              | .br46 => (do
                let i51 ← Zig.callM (Zig.checkIndex i4.len i43 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i43))
                let i52 ← pure (Zig.lt false i42 i51)
                pure (.br31 i52))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br31 false))) : Zig.MM downLeastLocals downLeastExit) with
        | .br31 v31 => (do
          if v31 then (do
            let i56 ← pure ((← get).c)
            let i57 ← Zig.add false i56 (1 : BitVec 64)
            let _i58 ← modify (fun s => { s with c := i57 })
            pure .br24)
          else (do
            pure .br24))
        | e => pure e) : Zig.MM downLeastLocals downLeastExit) with
      | .br24 => (do
        match ← ((do
          let i62 ← pure ((← get).c)
          let i63 ← pure i4.len
          let i64 ← pure (Zig.lt false i62 i63)
          match ← ((do
            if i64 then (do
              pure .br65)
            else (do
              throw (.site downLeastLocals 68 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
          | .br65 => (do
            let i70 ← Zig.callM (Zig.checkIndex i4.len i62 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i62))
            let i71 ← pure ((← get).i)
            let i72 ← pure i4.len
            let i73 ← pure (Zig.lt false i71 i72)
            match ← ((do
              if i73 then (do
                pure .br74)
              else (do
                throw (.site downLeastLocals 77 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
            | .br74 => (do
              let i79 ← Zig.callM (Zig.checkIndex i4.len i71 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i71))
              let i80 ← pure (Zig.ge false i70 i79)
              if i80 then (do
                pure .br7)
              else (do
                pure .br61))
            | e => pure e)
          | e => pure e) : Zig.MM downLeastLocals downLeastExit) with
        | .br61 => (do
          let i84 ← pure ((← get).i)
          let i85 ← pure i4.len
          let i86 ← pure (Zig.lt false i84 i85)
          match ← ((do
            if i86 then (do
              pure .br87)
            else (do
              throw (.site downLeastLocals 90 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
          | .br87 => (do
            let i92 ← Zig.callM (Zig.checkIndex i4.len i84 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i84))
            let i93 ← pure ((← get).i)
            let i94 ← pure i4.len
            let i95 ← pure (Zig.lt false i93 i94)
            match ← ((do
              if i95 then (do
                pure .br96)
              else (do
                throw (.site downLeastLocals 99 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
            | .br96 => (do
              let i101 ← Zig.callM (Zig.checkIndex i4.len i93) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i93))
              let i102 ← pure ((← get).c)
              let i103 ← pure i4.len
              let i104 ← pure (Zig.lt false i102 i103)
              match ← ((do
                if i104 then (do
                  pure .br105)
                else (do
                  throw (.site downLeastLocals 108 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
              | .br105 => (do
                let i110 ← Zig.callM (Zig.checkIndex i4.len i102 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i102))
                let _i111 ← Zig.store (α := BitVec 32) 4 i101 i110
                let i112 ← pure ((← get).c)
                let i113 ← pure i4.len
                let i114 ← pure (Zig.lt false i112 i113)
                match ← ((do
                  if i114 then (do
                    pure .br115)
                  else (do
                    throw (.site downLeastLocals 118 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
                | .br115 => (do
                  let i120 ← Zig.callM (Zig.checkIndex i4.len i112) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i112))
                  let _i121 ← Zig.store (α := BitVec 32) 4 i120 i92
                  let i122 ← pure ((← get).c)
                  let _i123 ← modify (fun s => { s with i := i122 })
                  pure .br9)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM downLeastLocals downLeastExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def downLeast (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (downLeast.loop8 i4) downLeast.again8) : Zig.MM downLeastLocals downLeastExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM downLeastLocals downLeastExit).run' (default : downLeastLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] downLeast.loop8 downLeast

structure leftOnlyLocals where
  i : BitVec 64
  deriving Inhabited

inductive leftOnlyExit where
  | ret
  | br7
  | br13
  | br24
  | br33
  | br21
  | br46
  | br55
  | br63
  | br72
  | br9
  | rep8

def leftOnly.again8 : leftOnlyExit → Bool
  | .rep8 => true
  | _ => false

def leftOnly.loop8 (i4 : Zig.Slice) : Zig.MM leftOnlyLocals leftOnlyExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← Zig.mul false (2 : BitVec 64) i10
    let i12 ← Zig.add false i11 (1 : BitVec 64)
    match ← ((do
      let i14 ← pure i4.len
      let i15 ← pure (i12)
      let i16 ← pure (i14)
      let i17 ← pure (Zig.ge false i15 i16)
      if i17 then (do
        pure .br7)
      else (do
        pure .br13)) : Zig.MM leftOnlyLocals leftOnlyExit) with
    | .br13 => (do
      match ← ((do
        let i22 ← pure i4.len
        let i23 ← pure (Zig.lt false i12 i22)
        match ← ((do
          if i23 then (do
            pure .br24)
          else (do
            throw (.site leftOnlyLocals 27 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
        | .br24 => (do
          let i29 ← Zig.callM (Zig.checkIndex i4.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i12))
          let i30 ← pure ((← get).i)
          let i31 ← pure i4.len
          let i32 ← pure (Zig.lt false i30 i31)
          match ← ((do
            if i32 then (do
              pure .br33)
            else (do
              throw (.site leftOnlyLocals 36 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
          | .br33 => (do
            let i38 ← Zig.callM (Zig.checkIndex i4.len i30 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i30))
            let i39 ← pure (Zig.ge false i29 i38)
            if i39 then (do
              pure .br7)
            else (do
              pure .br21))
          | e => pure e)
        | e => pure e) : Zig.MM leftOnlyLocals leftOnlyExit) with
      | .br21 => (do
        let i43 ← pure ((← get).i)
        let i44 ← pure i4.len
        let i45 ← pure (Zig.lt false i43 i44)
        match ← ((do
          if i45 then (do
            pure .br46)
          else (do
            throw (.site leftOnlyLocals 49 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
        | .br46 => (do
          let i51 ← Zig.callM (Zig.checkIndex i4.len i43 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i43))
          let i52 ← pure ((← get).i)
          let i53 ← pure i4.len
          let i54 ← pure (Zig.lt false i52 i53)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site leftOnlyLocals 58 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
          | .br55 => (do
            let i60 ← Zig.callM (Zig.checkIndex i4.len i52) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i52))
            let i61 ← pure i4.len
            let i62 ← pure (Zig.lt false i12 i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site leftOnlyLocals 66 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
            | .br63 => (do
              let i68 ← Zig.callM (Zig.checkIndex i4.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i12))
              let _i69 ← Zig.store (α := BitVec 32) 4 i60 i68
              let i70 ← pure i4.len
              let i71 ← pure (Zig.lt false i12 i70)
              match ← ((do
                if i71 then (do
                  pure .br72)
                else (do
                  throw (.site leftOnlyLocals 75 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
              | .br72 => (do
                let i77 ← Zig.callM (Zig.checkIndex i4.len i12) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i12))
                let _i78 ← Zig.store (α := BitVec 32) 4 i77 i51
                let _i79 ← modify (fun s => { s with i := i12 })
                pure .br9)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM leftOnlyLocals leftOnlyExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def leftOnly (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (leftOnly.loop8 i4) leftOnly.again8) : Zig.MM leftOnlyLocals leftOnlyExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM leftOnlyLocals leftOnlyExit).run' (default : leftOnlyLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] leftOnly.loop8 leftOnly

structure lostLocals where
  i : BitVec 64
  deriving Inhabited

inductive lostExit where
  | ret
  | br23
  | br31
  | br8
  | br19
  | br44
  | br52
  | br15
  | br10
  | rep9

def lost.again9 : lostExit → Bool
  | .rep9 => true
  | _ => false

def lost.loop9 (i5 : Zig.Slice) : Zig.MM lostLocals lostExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure (i11)
    let i13 ← pure (Zig.gt false i12 (0 : BitVec 64))
    if i13 then (do
      match ← ((do
        let i16 ← pure ((← get).i)
        let i17 ← Zig.sub false i16 (1 : BitVec 64)
        let i18 ← Zig.divTrunc false i17 (2 : BitVec 64)
        match ← ((do
          let i20 ← pure ((← get).i)
          let i21 ← pure i5.len
          let i22 ← pure (Zig.lt false i20 i21)
          match ← ((do
            if i22 then (do
              pure .br23)
            else (do
              throw (.site lostLocals 26 .outOfBounds))) : Zig.MM lostLocals lostExit) with
          | .br23 => (do
            let i28 ← Zig.callM (Zig.checkIndex i5.len i20 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i20))
            let i29 ← pure i5.len
            let i30 ← pure (Zig.lt false i18 i29)
            match ← ((do
              if i30 then (do
                pure .br31)
              else (do
                throw (.site lostLocals 34 .outOfBounds))) : Zig.MM lostLocals lostExit) with
            | .br31 => (do
              let i36 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i18))
              let i37 ← pure (Zig.ge false i28 i36)
              if i37 then (do
                pure .br8)
              else (do
                pure .br19))
            | e => pure e)
          | e => pure e) : Zig.MM lostLocals lostExit) with
        | .br19 => (do
          let i41 ← pure ((← get).i)
          let i42 ← pure i5.len
          let i43 ← pure (Zig.lt false i41 i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site lostLocals 47 .outOfBounds))) : Zig.MM lostLocals lostExit) with
          | .br44 => (do
            let i49 ← Zig.callM (Zig.checkIndex i5.len i41) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elem 4 i41))
            let i50 ← pure i5.len
            let i51 ← pure (Zig.lt false i18 i50)
            match ← ((do
              if i51 then (do
                pure .br52)
              else (do
                throw (.site lostLocals 55 .outOfBounds))) : Zig.MM lostLocals lostExit) with
            | .br52 => (do
              let i57 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i18))
              let _i58 ← Zig.store (α := BitVec 32) 4 i49 i57
              let _i59 ← modify (fun s => { s with i := i18 })
              pure .br15)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM lostLocals lostExit) with
      | .br15 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM lostLocals lostExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def lost (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (lost.loop9 i5) lost.again9) : Zig.MM lostLocals lostExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM lostLocals lostExit).run' (default : lostLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] lost.loop9 lost

structure soonestLocals where
  heap : Zig.Ptr
  n : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive soonestExit where
  | ret (v : BitVec 32)
  | br42
  | br51
  | br27
  | br38
  | br65
  | br73
  | br81
  | br34
  | br29
  | br23
  | br18
  | br16
  | rep28
  | rep17

def soonest.again28 : soonestExit → Bool
  | .rep28 => true
  | _ => false

def soonest.again17 : soonestExit → Bool
  | .rep17 => true
  | _ => false

def soonest.loop28 (i3 : Zig.Ptr) : Zig.MM soonestLocals soonestExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i30 ← pure ((← get).i)
    let i31 ← pure (i30)
    let i32 ← pure (Zig.gt false i31 (0 : BitVec 64))
    if i32 then (do
      match ← ((do
        let i35 ← pure ((← get).i)
        let i36 ← Zig.sub false i35 (1 : BitVec 64)
        let i37 ← Zig.divTrunc false i36 (2 : BitVec 64)
        match ← ((do
          let i39 ← Zig.callM (Zig.loadCopy (Vector (Job) 16) 128 4 i3 (Zig.Bytes.Copy.items 16 8 (Zig.Bytes.Copy.fields 8 [(0, 4, (Zig.Bytes.Copy.leaf (BitVec 32))), (4, 4, (Zig.Bytes.Copy.leaf (BitVec 32)))])))
          let i40 ← pure ((← get).i)
          let i41 ← pure (Zig.lt false i40 (16 : BitVec 64))
          match ← ((do
            if i41 then (do
              pure .br42)
            else (do
              throw (.site soonestLocals 45 .outOfBounds))) : Zig.MM soonestLocals soonestExit) with
          | .br42 => (do
            let i47 ← Zig.callR (Zig.Bytes.item (Job) i39 16 8 i40 >>= fun bs => Zig.Bytes.get (Job) bs 0)
            let i48 ← pure ((i47).due)
            let i49 ← Zig.callM (Zig.loadCopy (Vector (Job) 16) 128 4 i3 (Zig.Bytes.Copy.items 16 8 (Zig.Bytes.Copy.fields 8 [(0, 4, (Zig.Bytes.Copy.leaf (BitVec 32))), (4, 4, (Zig.Bytes.Copy.leaf (BitVec 32)))])))
            let i50 ← pure (Zig.lt false i37 (16 : BitVec 64))
            match ← ((do
              if i50 then (do
                pure .br51)
              else (do
                throw (.site soonestLocals 54 .outOfBounds))) : Zig.MM soonestLocals soonestExit) with
            | .br51 => (do
              let i56 ← Zig.callR (Zig.Bytes.item (Job) i49 16 8 i37 >>= fun bs => Zig.Bytes.get (Job) bs 0)
              let i57 ← pure ((i56).due)
              let i58 ← pure (Zig.ge false i48 i57)
              if i58 then (do
                pure .br27)
              else (do
                pure .br38))
            | e => pure e)
          | e => pure e) : Zig.MM soonestLocals soonestExit) with
        | .br38 => (do
          let i62 ← Zig.callM (Zig.loadCopy (Vector (Job) 16) 128 4 i3 (Zig.Bytes.Copy.items 16 8 (Zig.Bytes.Copy.fields 8 [(0, 4, (Zig.Bytes.Copy.leaf (BitVec 32))), (4, 4, (Zig.Bytes.Copy.leaf (BitVec 32)))])))
          let i63 ← pure ((← get).i)
          let i64 ← pure (Zig.lt false i63 (16 : BitVec 64))
          match ← ((do
            if i64 then (do
              pure .br65)
            else (do
              throw (.site soonestLocals 68 .outOfBounds))) : Zig.MM soonestLocals soonestExit) with
          | .br65 => (do
            let i70 ← Zig.callR (Zig.Bytes.item (Job) i62 16 8 i63 >>= fun bs => Zig.Bytes.get (Job) bs 0)
            let i71 ← pure ((← get).i)
            let i72 ← pure (Zig.lt false i71 (16 : BitVec 64))
            match ← ((do
              if i72 then (do
                pure .br73)
              else (do
                throw (.site soonestLocals 76 .outOfBounds))) : Zig.MM soonestLocals soonestExit) with
            | .br73 => (do
              let i78 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i71) >>= fun _ => Zig.callM (Zig.ptrProject i3 (·.elem 8 i71))
              let i79 ← Zig.callM (Zig.loadCopy (Vector (Job) 16) 128 4 i3 (Zig.Bytes.Copy.items 16 8 (Zig.Bytes.Copy.fields 8 [(0, 4, (Zig.Bytes.Copy.leaf (BitVec 32))), (4, 4, (Zig.Bytes.Copy.leaf (BitVec 32)))])))
              let i80 ← pure (Zig.lt false i37 (16 : BitVec 64))
              match ← ((do
                if i80 then (do
                  pure .br81)
                else (do
                  throw (.site soonestLocals 84 .outOfBounds))) : Zig.MM soonestLocals soonestExit) with
              | .br81 => (do
                let i86 ← Zig.callR (Zig.Bytes.item (Job) i79 16 8 i37 >>= fun bs => Zig.Bytes.get (Job) bs 0)
                let _i87 ← Zig.store (α := Job) 4 i78 i86
                let i88 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i37) >>= fun _ => Zig.callM (Zig.ptrProject i3 (·.elem 8 i37))
                let _i89 ← Zig.store (α := Job) 4 i88 i70
                let _i90 ← modify (fun s => { s with i := i37 })
                pure .br34)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM soonestLocals soonestExit) with
      | .br34 => (do
        pure .br29)
      | e => pure e)
    else (do
      pure .br27)) : Zig.MM soonestLocals soonestExit) with
  | .br29 => (do
    pure .rep28)
  | e => pure e

def soonest.loop17 (i3 : Zig.Ptr) : Zig.MM soonestLocals soonestExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i19 ← pure ((← get).n)
    let i20 ← pure (i19)
    let i21 ← pure (Zig.lt false i20 (3 : BitVec 64))
    if i21 then (do
      match ← ((do
        let i25 ← pure ((← get).n)
        let _i26 ← modify (fun s => { s with i := i25 })
        match ← ((do
          Zig.loop (soonest.loop28 i3) soonest.again28) : Zig.MM soonestLocals soonestExit) with
        | .br27 => (do
          pure .br23)
        | e => pure e) : Zig.MM soonestLocals soonestExit) with
      | .br23 => (do
        let i96 ← pure ((← get).n)
        let i97 ← Zig.add false i96 (1 : BitVec 64)
        let _i98 ← modify (fun s => { s with n := i97 })
        pure .br18)
      | e => pure e)
    else (do
      pure .br16)) : Zig.MM soonestLocals soonestExit) with
  | .br18 => (do
    pure .rep17)
  | e => pure e

def soonest (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let s3 ← Zig.allocStack 128 4
  let e ← ((do
    let i3 ← pure (← get).heap
    let _i4 ← Zig.storeUndef (Vector (Job) 16) 4 i3
    let i5 ← pure i3
    let i6 ← Zig.load (Job) 4 p0
    let _i7 ← Zig.store (α := Job) 4 i5 i6
    let i8 ← Zig.callM (Zig.ptrProject i3 (·.elem 8 (1 : BitVec 64)))
    let i9 ← Zig.load (Job) 4 p1
    let _i10 ← Zig.store (α := Job) 4 i8 i9
    let i11 ← Zig.callM (Zig.ptrProject i3 (·.elem 8 (2 : BitVec 64)))
    let i12 ← Zig.load (Job) 4 p2
    let _i13 ← Zig.store (α := Job) 4 i11 i12
    let _i15 ← modify (fun s => { s with n := (1 : BitVec 64) })
    match ← ((do
      Zig.loop (soonest.loop17 i3) soonest.again17) : Zig.MM soonestLocals soonestExit) with
    | .br16 => (do
      let i102 ← Zig.callM (Zig.loadCopy (Vector (Job) 16) 128 4 i3 (Zig.Bytes.Copy.items 16 8 (Zig.Bytes.Copy.fields 8 [(0, 4, (Zig.Bytes.Copy.leaf (BitVec 32))), (4, 4, (Zig.Bytes.Copy.leaf (BitVec 32)))])))
      let i103 ← Zig.callR (Zig.Bytes.item (Job) i102 16 8 (0 : BitVec 64) >>= fun bs => Zig.Bytes.get (Job) bs 0)
      let i104 ← pure ((i103).due)
      pure (.ret i104))
    | e => pure e) : Zig.MM soonestLocals soonestExit).run' { (default : soonestLocals) with heap := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] soonest.loop28 soonest.loop17 soonest

structure upLocals where
  i : BitVec 64
  deriving Inhabited

inductive upExit where
  | ret
  | br23
  | br31
  | br8
  | br19
  | br44
  | br53
  | br61
  | br70
  | br15
  | br10
  | rep9

def up.again9 : upExit → Bool
  | .rep9 => true
  | _ => false

def up.loop9 (i5 : Zig.Slice) : Zig.MM upLocals upExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure (i11)
    let i13 ← pure (Zig.gt false i12 (0 : BitVec 64))
    if i13 then (do
      match ← ((do
        let i16 ← pure ((← get).i)
        let i17 ← Zig.sub false i16 (1 : BitVec 64)
        let i18 ← Zig.divTrunc false i17 (2 : BitVec 64)
        match ← ((do
          let i20 ← pure ((← get).i)
          let i21 ← pure i5.len
          let i22 ← pure (Zig.lt false i20 i21)
          match ← ((do
            if i22 then (do
              pure .br23)
            else (do
              throw (.site upLocals 26 .outOfBounds))) : Zig.MM upLocals upExit) with
          | .br23 => (do
            let i28 ← Zig.callM (Zig.checkIndex i5.len i20 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i20))
            let i29 ← pure i5.len
            let i30 ← pure (Zig.lt false i18 i29)
            match ← ((do
              if i30 then (do
                pure .br31)
              else (do
                throw (.site upLocals 34 .outOfBounds))) : Zig.MM upLocals upExit) with
            | .br31 => (do
              let i36 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i18))
              let i37 ← pure (Zig.ge false i28 i36)
              if i37 then (do
                pure .br8)
              else (do
                pure .br19))
            | e => pure e)
          | e => pure e) : Zig.MM upLocals upExit) with
        | .br19 => (do
          let i41 ← pure ((← get).i)
          let i42 ← pure i5.len
          let i43 ← pure (Zig.lt false i41 i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site upLocals 47 .outOfBounds))) : Zig.MM upLocals upExit) with
          | .br44 => (do
            let i49 ← Zig.callM (Zig.checkIndex i5.len i41 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i41))
            let i50 ← pure ((← get).i)
            let i51 ← pure i5.len
            let i52 ← pure (Zig.lt false i50 i51)
            match ← ((do
              if i52 then (do
                pure .br53)
              else (do
                throw (.site upLocals 56 .outOfBounds))) : Zig.MM upLocals upExit) with
            | .br53 => (do
              let i58 ← Zig.callM (Zig.checkIndex i5.len i50) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elem 4 i50))
              let i59 ← pure i5.len
              let i60 ← pure (Zig.lt false i18 i59)
              match ← ((do
                if i60 then (do
                  pure .br61)
                else (do
                  throw (.site upLocals 64 .outOfBounds))) : Zig.MM upLocals upExit) with
              | .br61 => (do
                let i66 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i18))
                let _i67 ← Zig.store (α := BitVec 32) 4 i58 i66
                let i68 ← pure i5.len
                let i69 ← pure (Zig.lt false i18 i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site upLocals 73 .outOfBounds))) : Zig.MM upLocals upExit) with
                | .br70 => (do
                  let i75 ← Zig.callM (Zig.checkIndex i5.len i18) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elem 4 i18))
                  let _i76 ← Zig.store (α := BitVec 32) 4 i75 i49
                  let _i77 ← modify (fun s => { s with i := i18 })
                  pure .br15)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM upLocals upExit) with
      | .br15 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM upLocals upExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def up (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (up.loop9 i5) up.again9) : Zig.MM upLocals upExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM upLocals upExit).run' (default : upLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] up.loop9 up

structure upMaxLocals where
  i : BitVec 64
  deriving Inhabited

inductive upMaxExit where
  | ret
  | br23
  | br31
  | br8
  | br19
  | br45
  | br54
  | br62
  | br71
  | br15
  | br10
  | rep9

def upMax.again9 : upMaxExit → Bool
  | .rep9 => true
  | _ => false

def upMax.loop9 (i5 : Zig.Slice) : Zig.MM upMaxLocals upMaxExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure (i11)
    let i13 ← pure (Zig.gt false i12 (0 : BitVec 64))
    if i13 then (do
      match ← ((do
        let i16 ← pure ((← get).i)
        let i17 ← Zig.sub false i16 (1 : BitVec 64)
        let i18 ← Zig.divTrunc false i17 (2 : BitVec 64)
        match ← ((do
          let i20 ← pure ((← get).i)
          let i21 ← pure i5.len
          let i22 ← pure (Zig.lt false i20 i21)
          match ← ((do
            if i22 then (do
              pure .br23)
            else (do
              throw (.site upMaxLocals 26 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
          | .br23 => (do
            let i28 ← Zig.callM (Zig.checkIndex i5.len i20 >>= fun _ => Zig.load (BitVec 16) 2 (i5.ptr.elem 2 i20))
            let i29 ← pure i5.len
            let i30 ← pure (Zig.lt false i18 i29)
            match ← ((do
              if i30 then (do
                pure .br31)
              else (do
                throw (.site upMaxLocals 34 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
            | .br31 => (do
              let i36 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 16) 2 (i5.ptr.elem 2 i18))
              let i37 ← pure (Zig.gt true i28 i36)
              let i38 ← pure (!i37)
              if i38 then (do
                pure .br8)
              else (do
                pure .br19))
            | e => pure e)
          | e => pure e) : Zig.MM upMaxLocals upMaxExit) with
        | .br19 => (do
          let i42 ← pure ((← get).i)
          let i43 ← pure i5.len
          let i44 ← pure (Zig.lt false i42 i43)
          match ← ((do
            if i44 then (do
              pure .br45)
            else (do
              throw (.site upMaxLocals 48 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
          | .br45 => (do
            let i50 ← Zig.callM (Zig.checkIndex i5.len i42 >>= fun _ => Zig.load (BitVec 16) 2 (i5.ptr.elem 2 i42))
            let i51 ← pure ((← get).i)
            let i52 ← pure i5.len
            let i53 ← pure (Zig.lt false i51 i52)
            match ← ((do
              if i53 then (do
                pure .br54)
              else (do
                throw (.site upMaxLocals 57 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
            | .br54 => (do
              let i59 ← Zig.callM (Zig.checkIndex i5.len i51) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elem 2 i51))
              let i60 ← pure i5.len
              let i61 ← pure (Zig.lt false i18 i60)
              match ← ((do
                if i61 then (do
                  pure .br62)
                else (do
                  throw (.site upMaxLocals 65 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
              | .br62 => (do
                let i67 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 16) 2 (i5.ptr.elem 2 i18))
                let _i68 ← Zig.store (α := BitVec 16) 2 i59 i67
                let i69 ← pure i5.len
                let i70 ← pure (Zig.lt false i18 i69)
                match ← ((do
                  if i70 then (do
                    pure .br71)
                  else (do
                    throw (.site upMaxLocals 74 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
                | .br71 => (do
                  let i76 ← Zig.callM (Zig.checkIndex i5.len i18) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elem 2 i18))
                  let _i77 ← Zig.store (α := BitVec 16) 2 i76 i50
                  let _i78 ← modify (fun s => { s with i := i18 })
                  pure .br15)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM upMaxLocals upMaxExit) with
      | .br15 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM upMaxLocals upMaxExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def upMax (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (upMax.loop9 i5) upMax.again9) : Zig.MM upMaxLocals upMaxExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM upMaxLocals upMaxExit).run' (default : upMaxLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] upMax.loop9 upMax

structure wideLocals where
  i : BitVec 64
  deriving Inhabited

inductive wideExit where
  | ret
  | br23
  | br31
  | br8
  | br19
  | br44
  | br53
  | br61
  | br70
  | br15
  | br10
  | rep9

def wide.again9 : wideExit → Bool
  | .rep9 => true
  | _ => false

def wide.loop9 (i5 : Zig.Slice) : Zig.MM wideLocals wideExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure (i11)
    let i13 ← pure (Zig.gt false i12 (0 : BitVec 64))
    if i13 then (do
      match ← ((do
        let i16 ← pure ((← get).i)
        let i17 ← Zig.sub false i16 (1 : BitVec 64)
        let i18 ← Zig.divTrunc false i17 (4 : BitVec 64)
        match ← ((do
          let i20 ← pure ((← get).i)
          let i21 ← pure i5.len
          let i22 ← pure (Zig.lt false i20 i21)
          match ← ((do
            if i22 then (do
              pure .br23)
            else (do
              throw (.site wideLocals 26 .outOfBounds))) : Zig.MM wideLocals wideExit) with
          | .br23 => (do
            let i28 ← Zig.callM (Zig.checkIndex i5.len i20 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i20))
            let i29 ← pure i5.len
            let i30 ← pure (Zig.lt false i18 i29)
            match ← ((do
              if i30 then (do
                pure .br31)
              else (do
                throw (.site wideLocals 34 .outOfBounds))) : Zig.MM wideLocals wideExit) with
            | .br31 => (do
              let i36 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i18))
              let i37 ← pure (Zig.ge false i28 i36)
              if i37 then (do
                pure .br8)
              else (do
                pure .br19))
            | e => pure e)
          | e => pure e) : Zig.MM wideLocals wideExit) with
        | .br19 => (do
          let i41 ← pure ((← get).i)
          let i42 ← pure i5.len
          let i43 ← pure (Zig.lt false i41 i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site wideLocals 47 .outOfBounds))) : Zig.MM wideLocals wideExit) with
          | .br44 => (do
            let i49 ← Zig.callM (Zig.checkIndex i5.len i41 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i41))
            let i50 ← pure ((← get).i)
            let i51 ← pure i5.len
            let i52 ← pure (Zig.lt false i50 i51)
            match ← ((do
              if i52 then (do
                pure .br53)
              else (do
                throw (.site wideLocals 56 .outOfBounds))) : Zig.MM wideLocals wideExit) with
            | .br53 => (do
              let i58 ← Zig.callM (Zig.checkIndex i5.len i50) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elem 4 i50))
              let i59 ← pure i5.len
              let i60 ← pure (Zig.lt false i18 i59)
              match ← ((do
                if i60 then (do
                  pure .br61)
                else (do
                  throw (.site wideLocals 64 .outOfBounds))) : Zig.MM wideLocals wideExit) with
              | .br61 => (do
                let i66 ← Zig.callM (Zig.checkIndex i5.len i18 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i18))
                let _i67 ← Zig.store (α := BitVec 32) 4 i58 i66
                let i68 ← pure i5.len
                let i69 ← pure (Zig.lt false i18 i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site wideLocals 73 .outOfBounds))) : Zig.MM wideLocals wideExit) with
                | .br70 => (do
                  let i75 ← Zig.callM (Zig.checkIndex i5.len i18) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elem 4 i18))
                  let _i76 ← Zig.store (α := BitVec 32) 4 i75 i49
                  let _i77 ← modify (fun s => { s with i := i18 })
                  pure .br15)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM wideLocals wideExit) with
      | .br15 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM wideLocals wideExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def wide (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (wide.loop9 i5) wide.again9) : Zig.MM wideLocals wideExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM wideLocals wideExit).run' (default : wideLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] wide.loop9 wide

structure wrongChildLocals where
  i : BitVec 64
  c : BitVec 64
  deriving Inhabited

inductive wrongChildExit where
  | ret
  | br7
  | br15
  | br37
  | br46
  | br31 (v : Bool)
  | br24
  | br65
  | br74
  | br61
  | br87
  | br96
  | br105
  | br115
  | br9
  | rep8

def wrongChild.again8 : wrongChildExit → Bool
  | .rep8 => true
  | _ => false

def wrongChild.loop8 (i4 : Zig.Slice) : Zig.MM wrongChildLocals wrongChildExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← Zig.mul false (2 : BitVec 64) i11
    let i13 ← Zig.add false i12 (1 : BitVec 64)
    let _i14 ← modify (fun s => { s with c := i13 })
    match ← ((do
      let i16 ← pure ((← get).c)
      let i17 ← pure i4.len
      let i18 ← pure (i16)
      let i19 ← pure (i17)
      let i20 ← pure (Zig.ge false i18 i19)
      if i20 then (do
        pure .br7)
      else (do
        pure .br15)) : Zig.MM wrongChildLocals wrongChildExit) with
    | .br15 => (do
      match ← ((do
        let i25 ← pure ((← get).c)
        let i26 ← Zig.add false i25 (1 : BitVec 64)
        let i27 ← pure i4.len
        let i28 ← pure (i26)
        let i29 ← pure (i27)
        let i30 ← pure (Zig.lt false i28 i29)
        match ← ((do
          if i30 then (do
            let i33 ← pure ((← get).c)
            let i34 ← Zig.add false i33 (1 : BitVec 64)
            let i35 ← pure i4.len
            let i36 ← pure (Zig.lt false i34 i35)
            match ← ((do
              if i36 then (do
                pure .br37)
              else (do
                throw (.site wrongChildLocals 40 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
            | .br37 => (do
              let i42 ← Zig.callM (Zig.checkIndex i4.len i34 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i34))
              let i43 ← pure ((← get).c)
              let i44 ← pure i4.len
              let i45 ← pure (Zig.lt false i43 i44)
              match ← ((do
                if i45 then (do
                  pure .br46)
                else (do
                  throw (.site wrongChildLocals 49 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
              | .br46 => (do
                let i51 ← Zig.callM (Zig.checkIndex i4.len i43 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i43))
                let i52 ← pure (Zig.gt false i42 i51)
                pure (.br31 i52))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br31 false))) : Zig.MM wrongChildLocals wrongChildExit) with
        | .br31 v31 => (do
          if v31 then (do
            let i56 ← pure ((← get).c)
            let i57 ← Zig.add false i56 (1 : BitVec 64)
            let _i58 ← modify (fun s => { s with c := i57 })
            pure .br24)
          else (do
            pure .br24))
        | e => pure e) : Zig.MM wrongChildLocals wrongChildExit) with
      | .br24 => (do
        match ← ((do
          let i62 ← pure ((← get).c)
          let i63 ← pure i4.len
          let i64 ← pure (Zig.lt false i62 i63)
          match ← ((do
            if i64 then (do
              pure .br65)
            else (do
              throw (.site wrongChildLocals 68 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
          | .br65 => (do
            let i70 ← Zig.callM (Zig.checkIndex i4.len i62 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i62))
            let i71 ← pure ((← get).i)
            let i72 ← pure i4.len
            let i73 ← pure (Zig.lt false i71 i72)
            match ← ((do
              if i73 then (do
                pure .br74)
              else (do
                throw (.site wrongChildLocals 77 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
            | .br74 => (do
              let i79 ← Zig.callM (Zig.checkIndex i4.len i71 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i71))
              let i80 ← pure (Zig.ge false i70 i79)
              if i80 then (do
                pure .br7)
              else (do
                pure .br61))
            | e => pure e)
          | e => pure e) : Zig.MM wrongChildLocals wrongChildExit) with
        | .br61 => (do
          let i84 ← pure ((← get).i)
          let i85 ← pure i4.len
          let i86 ← pure (Zig.lt false i84 i85)
          match ← ((do
            if i86 then (do
              pure .br87)
            else (do
              throw (.site wrongChildLocals 90 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
          | .br87 => (do
            let i92 ← Zig.callM (Zig.checkIndex i4.len i84 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i84))
            let i93 ← pure ((← get).i)
            let i94 ← pure i4.len
            let i95 ← pure (Zig.lt false i93 i94)
            match ← ((do
              if i95 then (do
                pure .br96)
              else (do
                throw (.site wrongChildLocals 99 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
            | .br96 => (do
              let i101 ← Zig.callM (Zig.checkIndex i4.len i93) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i93))
              let i102 ← pure ((← get).c)
              let i103 ← pure i4.len
              let i104 ← pure (Zig.lt false i102 i103)
              match ← ((do
                if i104 then (do
                  pure .br105)
                else (do
                  throw (.site wrongChildLocals 108 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
              | .br105 => (do
                let i110 ← Zig.callM (Zig.checkIndex i4.len i102 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i102))
                let _i111 ← Zig.store (α := BitVec 32) 4 i101 i110
                let i112 ← pure ((← get).c)
                let i113 ← pure i4.len
                let i114 ← pure (Zig.lt false i112 i113)
                match ← ((do
                  if i114 then (do
                    pure .br115)
                  else (do
                    throw (.site wrongChildLocals 118 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
                | .br115 => (do
                  let i120 ← Zig.callM (Zig.checkIndex i4.len i112) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i112))
                  let _i121 ← Zig.store (α := BitVec 32) 4 i120 i92
                  let i122 ← pure ((← get).c)
                  let _i123 ← modify (fun s => { s with i := i122 })
                  pure .br9)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM wrongChildLocals wrongChildExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def wrongChild (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (wrongChild.loop8 i4) wrongChild.again8) : Zig.MM wrongChildLocals wrongChildExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM wrongChildLocals wrongChildExit).run' (default : wrongChildLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] wrongChild.loop8 wrongChild

end Sift