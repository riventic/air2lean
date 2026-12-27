-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace Sift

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
  | br25
  | br34
  | br21 (v : Bool)
  | br16
  | br56
  | br65
  | br52 (v : Bool)
  | br47
  | br6
  | br78
  | br90
  | br99
  | br108
  | br118
  | br8
  | rep7

def down.again7 : downExit → Bool
  | .rep7 => true
  | _ => false

def down.loop7 (i3 : Zig.Slice) : Zig.MM downLocals downExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← Zig.mul false (2 : BitVec 64) i9
    let i11 ← Zig.add false i10 (1 : BitVec 64)
    let i12 ← Zig.add false i11 (1 : BitVec 64)
    let i14 ← pure ((← get).i)
    let _i15 ← modify (fun s => { s with m := i14 })
    match ← ((do
      let i17 ← pure i3.len
      let i18 ← pure (i11)
      let i19 ← pure (i17)
      let i20 ← pure (Zig.lt false i18 i19)
      match ← ((do
        if i20 then (do
          let i23 ← pure i3.len
          let i24 ← pure (Zig.lt false i11 i23)
          match ← ((do
            if i24 then (do
              pure .br25)
            else (do
              throw (.site downLocals 28 .outOfBounds))) : Zig.MM downLocals downExit) with
          | .br25 => (do
            let i30 ← Zig.callM (Zig.checkIndex i3.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i11))
            let i31 ← pure ((← get).m)
            let i32 ← pure i3.len
            let i33 ← pure (Zig.lt false i31 i32)
            match ← ((do
              if i33 then (do
                pure .br34)
              else (do
                throw (.site downLocals 37 .outOfBounds))) : Zig.MM downLocals downExit) with
            | .br34 => (do
              let i39 ← Zig.callM (Zig.checkIndex i3.len i31 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i31))
              let i40 ← pure (Zig.lt false i30 i39)
              pure (.br21 i40))
            | e => pure e)
          | e => pure e)
        else (do
          pure (.br21 false))) : Zig.MM downLocals downExit) with
      | .br21 v21 => (do
        if v21 then (do
          let _i44 ← modify (fun s => { s with m := i11 })
          pure .br16)
        else (do
          pure .br16))
      | e => pure e) : Zig.MM downLocals downExit) with
    | .br16 => (do
      match ← ((do
        let i48 ← pure i3.len
        let i49 ← pure (i12)
        let i50 ← pure (i48)
        let i51 ← pure (Zig.lt false i49 i50)
        match ← ((do
          if i51 then (do
            let i54 ← pure i3.len
            let i55 ← pure (Zig.lt false i12 i54)
            match ← ((do
              if i55 then (do
                pure .br56)
              else (do
                throw (.site downLocals 59 .outOfBounds))) : Zig.MM downLocals downExit) with
            | .br56 => (do
              let i61 ← Zig.callM (Zig.checkIndex i3.len i12 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i12))
              let i62 ← pure ((← get).m)
              let i63 ← pure i3.len
              let i64 ← pure (Zig.lt false i62 i63)
              match ← ((do
                if i64 then (do
                  pure .br65)
                else (do
                  throw (.site downLocals 68 .outOfBounds))) : Zig.MM downLocals downExit) with
              | .br65 => (do
                let i70 ← Zig.callM (Zig.checkIndex i3.len i62 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i62))
                let i71 ← pure (Zig.lt false i61 i70)
                pure (.br52 i71))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br52 false))) : Zig.MM downLocals downExit) with
        | .br52 v52 => (do
          if v52 then (do
            let _i75 ← modify (fun s => { s with m := i12 })
            pure .br47)
          else (do
            pure .br47))
        | e => pure e) : Zig.MM downLocals downExit) with
      | .br47 => (do
        match ← ((do
          let i79 ← pure ((← get).m)
          let i80 ← pure ((← get).i)
          let i81 ← pure (i79)
          let i82 ← pure (i80)
          let i83 ← pure (i81 == i82)
          if i83 then (do
            pure .br6)
          else (do
            pure .br78)) : Zig.MM downLocals downExit) with
        | .br78 => (do
          let i87 ← pure ((← get).i)
          let i88 ← pure i3.len
          let i89 ← pure (Zig.lt false i87 i88)
          match ← ((do
            if i89 then (do
              pure .br90)
            else (do
              throw (.site downLocals 93 .outOfBounds))) : Zig.MM downLocals downExit) with
          | .br90 => (do
            let i95 ← Zig.callM (Zig.checkIndex i3.len i87 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i87))
            let i96 ← pure ((← get).i)
            let i97 ← pure i3.len
            let i98 ← pure (Zig.lt false i96 i97)
            match ← ((do
              if i98 then (do
                pure .br99)
              else (do
                throw (.site downLocals 102 .outOfBounds))) : Zig.MM downLocals downExit) with
            | .br99 => (do
              let i104 ← Zig.callM (Zig.checkIndex i3.len i96) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i96))
              let i105 ← pure ((← get).m)
              let i106 ← pure i3.len
              let i107 ← pure (Zig.lt false i105 i106)
              match ← ((do
                if i107 then (do
                  pure .br108)
                else (do
                  throw (.site downLocals 111 .outOfBounds))) : Zig.MM downLocals downExit) with
              | .br108 => (do
                let i113 ← Zig.callM (Zig.checkIndex i3.len i105 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i105))
                let _i114 ← Zig.store (α := BitVec 32) 4 i104 i113
                let i115 ← pure ((← get).m)
                let i116 ← pure i3.len
                let i117 ← pure (Zig.lt false i115 i116)
                match ← ((do
                  if i117 then (do
                    pure .br118)
                  else (do
                    throw (.site downLocals 121 .outOfBounds))) : Zig.MM downLocals downExit) with
                | .br118 => (do
                  let i123 ← Zig.callM (Zig.checkIndex i3.len i115) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i115))
                  let _i124 ← Zig.store (α := BitVec 32) 4 i123 i95
                  let i125 ← pure ((← get).m)
                  let _i126 ← modify (fun s => { s with i := i125 })
                  pure .br8)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM downLocals downExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def down (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (⟨i2, p1⟩ : Zig.Slice)
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (down.loop7 i3) down.again7) : Zig.MM downLocals downExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM downLocals downExit).run' (default : downLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] down.loop7 down

structure downLeastLocals where
  i : BitVec 64
  c : BitVec 64
  deriving Inhabited

inductive downLeastExit where
  | ret
  | br6
  | br14
  | br36
  | br45
  | br30 (v : Bool)
  | br23
  | br64
  | br73
  | br60
  | br86
  | br95
  | br104
  | br114
  | br8
  | rep7

def downLeast.again7 : downLeastExit → Bool
  | .rep7 => true
  | _ => false

def downLeast.loop7 (i3 : Zig.Slice) : Zig.MM downLeastLocals downLeastExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← Zig.mul false (2 : BitVec 64) i10
    let i12 ← Zig.add false i11 (1 : BitVec 64)
    let _i13 ← modify (fun s => { s with c := i12 })
    match ← ((do
      let i15 ← pure ((← get).c)
      let i16 ← pure i3.len
      let i17 ← pure (i15)
      let i18 ← pure (i16)
      let i19 ← pure (Zig.ge false i17 i18)
      if i19 then (do
        pure .br6)
      else (do
        pure .br14)) : Zig.MM downLeastLocals downLeastExit) with
    | .br14 => (do
      match ← ((do
        let i24 ← pure ((← get).c)
        let i25 ← Zig.add false i24 (1 : BitVec 64)
        let i26 ← pure i3.len
        let i27 ← pure (i25)
        let i28 ← pure (i26)
        let i29 ← pure (Zig.lt false i27 i28)
        match ← ((do
          if i29 then (do
            let i32 ← pure ((← get).c)
            let i33 ← Zig.add false i32 (1 : BitVec 64)
            let i34 ← pure i3.len
            let i35 ← pure (Zig.lt false i33 i34)
            match ← ((do
              if i35 then (do
                pure .br36)
              else (do
                throw (.site downLeastLocals 39 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
            | .br36 => (do
              let i41 ← Zig.callM (Zig.checkIndex i3.len i33 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i33))
              let i42 ← pure ((← get).c)
              let i43 ← pure i3.len
              let i44 ← pure (Zig.lt false i42 i43)
              match ← ((do
                if i44 then (do
                  pure .br45)
                else (do
                  throw (.site downLeastLocals 48 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
              | .br45 => (do
                let i50 ← Zig.callM (Zig.checkIndex i3.len i42 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i42))
                let i51 ← pure (Zig.lt false i41 i50)
                pure (.br30 i51))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br30 false))) : Zig.MM downLeastLocals downLeastExit) with
        | .br30 v30 => (do
          if v30 then (do
            let i55 ← pure ((← get).c)
            let i56 ← Zig.add false i55 (1 : BitVec 64)
            let _i57 ← modify (fun s => { s with c := i56 })
            pure .br23)
          else (do
            pure .br23))
        | e => pure e) : Zig.MM downLeastLocals downLeastExit) with
      | .br23 => (do
        match ← ((do
          let i61 ← pure ((← get).c)
          let i62 ← pure i3.len
          let i63 ← pure (Zig.lt false i61 i62)
          match ← ((do
            if i63 then (do
              pure .br64)
            else (do
              throw (.site downLeastLocals 67 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
          | .br64 => (do
            let i69 ← Zig.callM (Zig.checkIndex i3.len i61 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i61))
            let i70 ← pure ((← get).i)
            let i71 ← pure i3.len
            let i72 ← pure (Zig.lt false i70 i71)
            match ← ((do
              if i72 then (do
                pure .br73)
              else (do
                throw (.site downLeastLocals 76 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
            | .br73 => (do
              let i78 ← Zig.callM (Zig.checkIndex i3.len i70 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i70))
              let i79 ← pure (Zig.ge false i69 i78)
              if i79 then (do
                pure .br6)
              else (do
                pure .br60))
            | e => pure e)
          | e => pure e) : Zig.MM downLeastLocals downLeastExit) with
        | .br60 => (do
          let i83 ← pure ((← get).i)
          let i84 ← pure i3.len
          let i85 ← pure (Zig.lt false i83 i84)
          match ← ((do
            if i85 then (do
              pure .br86)
            else (do
              throw (.site downLeastLocals 89 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
          | .br86 => (do
            let i91 ← Zig.callM (Zig.checkIndex i3.len i83 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i83))
            let i92 ← pure ((← get).i)
            let i93 ← pure i3.len
            let i94 ← pure (Zig.lt false i92 i93)
            match ← ((do
              if i94 then (do
                pure .br95)
              else (do
                throw (.site downLeastLocals 98 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
            | .br95 => (do
              let i100 ← Zig.callM (Zig.checkIndex i3.len i92) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i92))
              let i101 ← pure ((← get).c)
              let i102 ← pure i3.len
              let i103 ← pure (Zig.lt false i101 i102)
              match ← ((do
                if i103 then (do
                  pure .br104)
                else (do
                  throw (.site downLeastLocals 107 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
              | .br104 => (do
                let i109 ← Zig.callM (Zig.checkIndex i3.len i101 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i101))
                let _i110 ← Zig.store (α := BitVec 32) 4 i100 i109
                let i111 ← pure ((← get).c)
                let i112 ← pure i3.len
                let i113 ← pure (Zig.lt false i111 i112)
                match ← ((do
                  if i113 then (do
                    pure .br114)
                  else (do
                    throw (.site downLeastLocals 117 .outOfBounds))) : Zig.MM downLeastLocals downLeastExit) with
                | .br114 => (do
                  let i119 ← Zig.callM (Zig.checkIndex i3.len i111) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i111))
                  let _i120 ← Zig.store (α := BitVec 32) 4 i119 i91
                  let i121 ← pure ((← get).c)
                  let _i122 ← modify (fun s => { s with i := i121 })
                  pure .br8)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM downLeastLocals downLeastExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def downLeast (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (⟨i2, p1⟩ : Zig.Slice)
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (downLeast.loop7 i3) downLeast.again7) : Zig.MM downLeastLocals downLeastExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM downLeastLocals downLeastExit).run' (default : downLeastLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] downLeast.loop7 downLeast

structure leastLocals where
  heap : Zig.Ptr
  i : BitVec 64
  deriving Inhabited

inductive leastExit where
  | ret (v : BitVec 16)
  | br25
  | br33
  | br10
  | br21
  | br46
  | br54
  | br62
  | br17
  | br12
  | rep11

def least.again11 : leastExit → Bool
  | .rep11 => true
  | _ => false

def least.loop11 (i2 : Zig.Ptr) : Zig.MM leastLocals leastExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i13 ← pure ((← get).i)
    let i14 ← pure (i13)
    let i15 ← pure (Zig.gt false i14 (0 : BitVec 64))
    if i15 then (do
      match ← ((do
        let i18 ← pure ((← get).i)
        let i19 ← Zig.sub false i18 (1 : BitVec 64)
        let i20 ← Zig.divTrunc false i19 (2 : BitVec 64)
        match ← ((do
          let i22 ← Zig.callM (Zig.loadCopy (Vector (BitVec 16) 16) 32 2 i2 (Zig.Bytes.Copy.items 16 2 (Zig.Bytes.Copy.leaf (BitVec 16))))
          let i23 ← pure ((← get).i)
          let i24 ← pure (Zig.lt false i23 (16 : BitVec 64))
          match ← ((do
            if i24 then (do
              pure .br25)
            else (do
              throw (.site leastLocals 28 .outOfBounds))) : Zig.MM leastLocals leastExit) with
          | .br25 => (do
            let i30 ← Zig.callR (Zig.Bytes.item (BitVec 16) i22 16 2 i23 >>= fun bs => Zig.Bytes.get (BitVec 16) bs 0)
            let i31 ← Zig.callM (Zig.loadCopy (Vector (BitVec 16) 16) 32 2 i2 (Zig.Bytes.Copy.items 16 2 (Zig.Bytes.Copy.leaf (BitVec 16))))
            let i32 ← pure (Zig.lt false i20 (16 : BitVec 64))
            match ← ((do
              if i32 then (do
                pure .br33)
              else (do
                throw (.site leastLocals 36 .outOfBounds))) : Zig.MM leastLocals leastExit) with
            | .br33 => (do
              let i38 ← Zig.callR (Zig.Bytes.item (BitVec 16) i31 16 2 i20 >>= fun bs => Zig.Bytes.get (BitVec 16) bs 0)
              let i39 ← pure (Zig.ge false i30 i38)
              if i39 then (do
                pure .br10)
              else (do
                pure .br21))
            | e => pure e)
          | e => pure e) : Zig.MM leastLocals leastExit) with
        | .br21 => (do
          let i43 ← Zig.callM (Zig.loadCopy (Vector (BitVec 16) 16) 32 2 i2 (Zig.Bytes.Copy.items 16 2 (Zig.Bytes.Copy.leaf (BitVec 16))))
          let i44 ← pure ((← get).i)
          let i45 ← pure (Zig.lt false i44 (16 : BitVec 64))
          match ← ((do
            if i45 then (do
              pure .br46)
            else (do
              throw (.site leastLocals 49 .outOfBounds))) : Zig.MM leastLocals leastExit) with
          | .br46 => (do
            let i51 ← Zig.callR (Zig.Bytes.item (BitVec 16) i43 16 2 i44 >>= fun bs => Zig.Bytes.get (BitVec 16) bs 0)
            let i52 ← pure ((← get).i)
            let i53 ← pure (Zig.lt false i52 (16 : BitVec 64))
            match ← ((do
              if i53 then (do
                pure .br54)
              else (do
                throw (.site leastLocals 57 .outOfBounds))) : Zig.MM leastLocals leastExit) with
            | .br54 => (do
              let i59 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i52) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 2 i52))
              let i60 ← Zig.callM (Zig.loadCopy (Vector (BitVec 16) 16) 32 2 i2 (Zig.Bytes.Copy.items 16 2 (Zig.Bytes.Copy.leaf (BitVec 16))))
              let i61 ← pure (Zig.lt false i20 (16 : BitVec 64))
              match ← ((do
                if i61 then (do
                  pure .br62)
                else (do
                  throw (.site leastLocals 65 .outOfBounds))) : Zig.MM leastLocals leastExit) with
              | .br62 => (do
                let i67 ← Zig.callR (Zig.Bytes.item (BitVec 16) i60 16 2 i20 >>= fun bs => Zig.Bytes.get (BitVec 16) bs 0)
                let _i68 ← Zig.store (α := BitVec 16) 2 i59 i67
                let i69 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i20) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 2 i20))
                let _i70 ← Zig.store (α := BitVec 16) 2 i69 i51
                let _i71 ← modify (fun s => { s with i := i20 })
                pure .br17)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM leastLocals leastExit) with
      | .br17 => (do
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM leastLocals leastExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def least (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 16) := do
  let s2 ← Zig.allocStack 32 2
  let e ← ((do
    let i2 ← pure (← get).heap
    let _i3 ← Zig.storeUndef (Vector (BitVec 16) 16) 2 i2
    let i4 ← pure i2
    let _i5 ← Zig.store (α := BitVec 16) 2 i4 p0
    let i6 ← Zig.callM (Zig.ptrProject i2 (·.elem 2 (1 : BitVec 64)))
    let _i7 ← Zig.store (α := BitVec 16) 2 i6 p1
    let _i9 ← modify (fun s => { s with i := (1 : BitVec 64) })
    match ← ((do
      Zig.loop (least.loop11 i2) least.again11) : Zig.MM leastLocals leastExit) with
    | .br10 => (do
      let i76 ← Zig.callM (Zig.loadCopy (Vector (BitVec 16) 16) 32 2 i2 (Zig.Bytes.Copy.items 16 2 (Zig.Bytes.Copy.leaf (BitVec 16))))
      let i77 ← Zig.callR (Zig.Bytes.item (BitVec 16) i76 16 2 (0 : BitVec 64) >>= fun bs => Zig.Bytes.get (BitVec 16) bs 0)
      pure (.ret i77))
    | e => pure e) : Zig.MM leastLocals leastExit).run' { (default : leastLocals) with heap := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] least.loop11 least

structure leftOnlyLocals where
  i : BitVec 64
  deriving Inhabited

inductive leftOnlyExit where
  | ret
  | br6
  | br12
  | br23
  | br32
  | br20
  | br45
  | br54
  | br62
  | br71
  | br8
  | rep7

def leftOnly.again7 : leftOnlyExit → Bool
  | .rep7 => true
  | _ => false

def leftOnly.loop7 (i3 : Zig.Slice) : Zig.MM leftOnlyLocals leftOnlyExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← Zig.mul false (2 : BitVec 64) i9
    let i11 ← Zig.add false i10 (1 : BitVec 64)
    match ← ((do
      let i13 ← pure i3.len
      let i14 ← pure (i11)
      let i15 ← pure (i13)
      let i16 ← pure (Zig.ge false i14 i15)
      if i16 then (do
        pure .br6)
      else (do
        pure .br12)) : Zig.MM leftOnlyLocals leftOnlyExit) with
    | .br12 => (do
      match ← ((do
        let i21 ← pure i3.len
        let i22 ← pure (Zig.lt false i11 i21)
        match ← ((do
          if i22 then (do
            pure .br23)
          else (do
            throw (.site leftOnlyLocals 26 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
        | .br23 => (do
          let i28 ← Zig.callM (Zig.checkIndex i3.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i11))
          let i29 ← pure ((← get).i)
          let i30 ← pure i3.len
          let i31 ← pure (Zig.lt false i29 i30)
          match ← ((do
            if i31 then (do
              pure .br32)
            else (do
              throw (.site leftOnlyLocals 35 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
          | .br32 => (do
            let i37 ← Zig.callM (Zig.checkIndex i3.len i29 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i29))
            let i38 ← pure (Zig.ge false i28 i37)
            if i38 then (do
              pure .br6)
            else (do
              pure .br20))
          | e => pure e)
        | e => pure e) : Zig.MM leftOnlyLocals leftOnlyExit) with
      | .br20 => (do
        let i42 ← pure ((← get).i)
        let i43 ← pure i3.len
        let i44 ← pure (Zig.lt false i42 i43)
        match ← ((do
          if i44 then (do
            pure .br45)
          else (do
            throw (.site leftOnlyLocals 48 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
        | .br45 => (do
          let i50 ← Zig.callM (Zig.checkIndex i3.len i42 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i42))
          let i51 ← pure ((← get).i)
          let i52 ← pure i3.len
          let i53 ← pure (Zig.lt false i51 i52)
          match ← ((do
            if i53 then (do
              pure .br54)
            else (do
              throw (.site leftOnlyLocals 57 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
          | .br54 => (do
            let i59 ← Zig.callM (Zig.checkIndex i3.len i51) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i51))
            let i60 ← pure i3.len
            let i61 ← pure (Zig.lt false i11 i60)
            match ← ((do
              if i61 then (do
                pure .br62)
              else (do
                throw (.site leftOnlyLocals 65 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
            | .br62 => (do
              let i67 ← Zig.callM (Zig.checkIndex i3.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i11))
              let _i68 ← Zig.store (α := BitVec 32) 4 i59 i67
              let i69 ← pure i3.len
              let i70 ← pure (Zig.lt false i11 i69)
              match ← ((do
                if i70 then (do
                  pure .br71)
                else (do
                  throw (.site leftOnlyLocals 74 .outOfBounds))) : Zig.MM leftOnlyLocals leftOnlyExit) with
              | .br71 => (do
                let i76 ← Zig.callM (Zig.checkIndex i3.len i11) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i11))
                let _i77 ← Zig.store (α := BitVec 32) 4 i76 i50
                let _i78 ← modify (fun s => { s with i := i11 })
                pure .br8)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM leftOnlyLocals leftOnlyExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def leftOnly (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (⟨i2, p1⟩ : Zig.Slice)
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (leftOnly.loop7 i3) leftOnly.again7) : Zig.MM leftOnlyLocals leftOnlyExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM leftOnlyLocals leftOnlyExit).run' (default : leftOnlyLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] leftOnly.loop7 leftOnly

structure lostLocals where
  i : BitVec 64
  deriving Inhabited

inductive lostExit where
  | ret
  | br22
  | br30
  | br7
  | br18
  | br43
  | br51
  | br14
  | br9
  | rep8

def lost.again8 : lostExit → Bool
  | .rep8 => true
  | _ => false

def lost.loop8 (i4 : Zig.Slice) : Zig.MM lostLocals lostExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure (i10)
    let i12 ← pure (Zig.gt false i11 (0 : BitVec 64))
    if i12 then (do
      match ← ((do
        let i15 ← pure ((← get).i)
        let i16 ← Zig.sub false i15 (1 : BitVec 64)
        let i17 ← Zig.divTrunc false i16 (2 : BitVec 64)
        match ← ((do
          let i19 ← pure ((← get).i)
          let i20 ← pure i4.len
          let i21 ← pure (Zig.lt false i19 i20)
          match ← ((do
            if i21 then (do
              pure .br22)
            else (do
              throw (.site lostLocals 25 .outOfBounds))) : Zig.MM lostLocals lostExit) with
          | .br22 => (do
            let i27 ← Zig.callM (Zig.checkIndex i4.len i19 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i19))
            let i28 ← pure i4.len
            let i29 ← pure (Zig.lt false i17 i28)
            match ← ((do
              if i29 then (do
                pure .br30)
              else (do
                throw (.site lostLocals 33 .outOfBounds))) : Zig.MM lostLocals lostExit) with
            | .br30 => (do
              let i35 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i17))
              let i36 ← pure (Zig.ge false i27 i35)
              if i36 then (do
                pure .br7)
              else (do
                pure .br18))
            | e => pure e)
          | e => pure e) : Zig.MM lostLocals lostExit) with
        | .br18 => (do
          let i40 ← pure ((← get).i)
          let i41 ← pure i4.len
          let i42 ← pure (Zig.lt false i40 i41)
          match ← ((do
            if i42 then (do
              pure .br43)
            else (do
              throw (.site lostLocals 46 .outOfBounds))) : Zig.MM lostLocals lostExit) with
          | .br43 => (do
            let i48 ← Zig.callM (Zig.checkIndex i4.len i40) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i40))
            let i49 ← pure i4.len
            let i50 ← pure (Zig.lt false i17 i49)
            match ← ((do
              if i50 then (do
                pure .br51)
              else (do
                throw (.site lostLocals 54 .outOfBounds))) : Zig.MM lostLocals lostExit) with
            | .br51 => (do
              let i56 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i17))
              let _i57 ← Zig.store (α := BitVec 32) 4 i48 i56
              let _i58 ← modify (fun s => { s with i := i17 })
              pure .br14)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM lostLocals lostExit) with
      | .br14 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM lostLocals lostExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def lost (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (⟨i3, p1⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (lost.loop8 i4) lost.again8) : Zig.MM lostLocals lostExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM lostLocals lostExit).run' (default : lostLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] lost.loop8 lost

structure upMaxLocals where
  i : BitVec 64
  deriving Inhabited

inductive upMaxExit where
  | ret
  | br22
  | br30
  | br7
  | br18
  | br44
  | br53
  | br61
  | br70
  | br14
  | br9
  | rep8

def upMax.again8 : upMaxExit → Bool
  | .rep8 => true
  | _ => false

def upMax.loop8 (i4 : Zig.Slice) : Zig.MM upMaxLocals upMaxExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure (i10)
    let i12 ← pure (Zig.gt false i11 (0 : BitVec 64))
    if i12 then (do
      match ← ((do
        let i15 ← pure ((← get).i)
        let i16 ← Zig.sub false i15 (1 : BitVec 64)
        let i17 ← Zig.divTrunc false i16 (2 : BitVec 64)
        match ← ((do
          let i19 ← pure ((← get).i)
          let i20 ← pure i4.len
          let i21 ← pure (Zig.lt false i19 i20)
          match ← ((do
            if i21 then (do
              pure .br22)
            else (do
              throw (.site upMaxLocals 25 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
          | .br22 => (do
            let i27 ← Zig.callM (Zig.checkIndex i4.len i19 >>= fun _ => Zig.load (BitVec 16) 2 (i4.ptr.elem 2 i19))
            let i28 ← pure i4.len
            let i29 ← pure (Zig.lt false i17 i28)
            match ← ((do
              if i29 then (do
                pure .br30)
              else (do
                throw (.site upMaxLocals 33 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
            | .br30 => (do
              let i35 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 16) 2 (i4.ptr.elem 2 i17))
              let i36 ← pure (Zig.gt true i27 i35)
              let i37 ← pure (!i36)
              if i37 then (do
                pure .br7)
              else (do
                pure .br18))
            | e => pure e)
          | e => pure e) : Zig.MM upMaxLocals upMaxExit) with
        | .br18 => (do
          let i41 ← pure ((← get).i)
          let i42 ← pure i4.len
          let i43 ← pure (Zig.lt false i41 i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site upMaxLocals 47 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
          | .br44 => (do
            let i49 ← Zig.callM (Zig.checkIndex i4.len i41 >>= fun _ => Zig.load (BitVec 16) 2 (i4.ptr.elem 2 i41))
            let i50 ← pure ((← get).i)
            let i51 ← pure i4.len
            let i52 ← pure (Zig.lt false i50 i51)
            match ← ((do
              if i52 then (do
                pure .br53)
              else (do
                throw (.site upMaxLocals 56 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
            | .br53 => (do
              let i58 ← Zig.callM (Zig.checkIndex i4.len i50) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 2 i50))
              let i59 ← pure i4.len
              let i60 ← pure (Zig.lt false i17 i59)
              match ← ((do
                if i60 then (do
                  pure .br61)
                else (do
                  throw (.site upMaxLocals 64 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
              | .br61 => (do
                let i66 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 16) 2 (i4.ptr.elem 2 i17))
                let _i67 ← Zig.store (α := BitVec 16) 2 i58 i66
                let i68 ← pure i4.len
                let i69 ← pure (Zig.lt false i17 i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site upMaxLocals 73 .outOfBounds))) : Zig.MM upMaxLocals upMaxExit) with
                | .br70 => (do
                  let i75 ← Zig.callM (Zig.checkIndex i4.len i17) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 2 i17))
                  let _i76 ← Zig.store (α := BitVec 16) 2 i75 i49
                  let _i77 ← modify (fun s => { s with i := i17 })
                  pure .br14)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM upMaxLocals upMaxExit) with
      | .br14 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM upMaxLocals upMaxExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def upMax (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (⟨i3, p1⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (upMax.loop8 i4) upMax.again8) : Zig.MM upMaxLocals upMaxExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM upMaxLocals upMaxExit).run' (default : upMaxLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] upMax.loop8 upMax

structure upMinLocals where
  i : BitVec 64
  deriving Inhabited

inductive upMinExit where
  | ret
  | br22
  | br30
  | br7
  | br18
  | br43
  | br52
  | br60
  | br69
  | br14
  | br9
  | rep8

def upMin.again8 : upMinExit → Bool
  | .rep8 => true
  | _ => false

def upMin.loop8 (i4 : Zig.Slice) : Zig.MM upMinLocals upMinExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure (i10)
    let i12 ← pure (Zig.gt false i11 (0 : BitVec 64))
    if i12 then (do
      match ← ((do
        let i15 ← pure ((← get).i)
        let i16 ← Zig.sub false i15 (1 : BitVec 64)
        let i17 ← Zig.divTrunc false i16 (2 : BitVec 64)
        match ← ((do
          let i19 ← pure ((← get).i)
          let i20 ← pure i4.len
          let i21 ← pure (Zig.lt false i19 i20)
          match ← ((do
            if i21 then (do
              pure .br22)
            else (do
              throw (.site upMinLocals 25 .outOfBounds))) : Zig.MM upMinLocals upMinExit) with
          | .br22 => (do
            let i27 ← Zig.callM (Zig.checkIndex i4.len i19 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i19))
            let i28 ← pure i4.len
            let i29 ← pure (Zig.lt false i17 i28)
            match ← ((do
              if i29 then (do
                pure .br30)
              else (do
                throw (.site upMinLocals 33 .outOfBounds))) : Zig.MM upMinLocals upMinExit) with
            | .br30 => (do
              let i35 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i17))
              let i36 ← pure (Zig.ge false i27 i35)
              if i36 then (do
                pure .br7)
              else (do
                pure .br18))
            | e => pure e)
          | e => pure e) : Zig.MM upMinLocals upMinExit) with
        | .br18 => (do
          let i40 ← pure ((← get).i)
          let i41 ← pure i4.len
          let i42 ← pure (Zig.lt false i40 i41)
          match ← ((do
            if i42 then (do
              pure .br43)
            else (do
              throw (.site upMinLocals 46 .outOfBounds))) : Zig.MM upMinLocals upMinExit) with
          | .br43 => (do
            let i48 ← Zig.callM (Zig.checkIndex i4.len i40 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i40))
            let i49 ← pure ((← get).i)
            let i50 ← pure i4.len
            let i51 ← pure (Zig.lt false i49 i50)
            match ← ((do
              if i51 then (do
                pure .br52)
              else (do
                throw (.site upMinLocals 55 .outOfBounds))) : Zig.MM upMinLocals upMinExit) with
            | .br52 => (do
              let i57 ← Zig.callM (Zig.checkIndex i4.len i49) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i49))
              let i58 ← pure i4.len
              let i59 ← pure (Zig.lt false i17 i58)
              match ← ((do
                if i59 then (do
                  pure .br60)
                else (do
                  throw (.site upMinLocals 63 .outOfBounds))) : Zig.MM upMinLocals upMinExit) with
              | .br60 => (do
                let i65 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i17))
                let _i66 ← Zig.store (α := BitVec 32) 4 i57 i65
                let i67 ← pure i4.len
                let i68 ← pure (Zig.lt false i17 i67)
                match ← ((do
                  if i68 then (do
                    pure .br69)
                  else (do
                    throw (.site upMinLocals 72 .outOfBounds))) : Zig.MM upMinLocals upMinExit) with
                | .br69 => (do
                  let i74 ← Zig.callM (Zig.checkIndex i4.len i17) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i17))
                  let _i75 ← Zig.store (α := BitVec 32) 4 i74 i48
                  let _i76 ← modify (fun s => { s with i := i17 })
                  pure .br14)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM upMinLocals upMinExit) with
      | .br14 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM upMinLocals upMinExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def upMin (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (⟨i3, p1⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (upMin.loop8 i4) upMin.again8) : Zig.MM upMinLocals upMinExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM upMinLocals upMinExit).run' (default : upMinLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] upMin.loop8 upMin

structure wideLocals where
  i : BitVec 64
  deriving Inhabited

inductive wideExit where
  | ret
  | br22
  | br30
  | br7
  | br18
  | br43
  | br52
  | br60
  | br69
  | br14
  | br9
  | rep8

def wide.again8 : wideExit → Bool
  | .rep8 => true
  | _ => false

def wide.loop8 (i4 : Zig.Slice) : Zig.MM wideLocals wideExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure (i10)
    let i12 ← pure (Zig.gt false i11 (0 : BitVec 64))
    if i12 then (do
      match ← ((do
        let i15 ← pure ((← get).i)
        let i16 ← Zig.sub false i15 (1 : BitVec 64)
        let i17 ← Zig.divTrunc false i16 (4 : BitVec 64)
        match ← ((do
          let i19 ← pure ((← get).i)
          let i20 ← pure i4.len
          let i21 ← pure (Zig.lt false i19 i20)
          match ← ((do
            if i21 then (do
              pure .br22)
            else (do
              throw (.site wideLocals 25 .outOfBounds))) : Zig.MM wideLocals wideExit) with
          | .br22 => (do
            let i27 ← Zig.callM (Zig.checkIndex i4.len i19 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i19))
            let i28 ← pure i4.len
            let i29 ← pure (Zig.lt false i17 i28)
            match ← ((do
              if i29 then (do
                pure .br30)
              else (do
                throw (.site wideLocals 33 .outOfBounds))) : Zig.MM wideLocals wideExit) with
            | .br30 => (do
              let i35 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i17))
              let i36 ← pure (Zig.ge false i27 i35)
              if i36 then (do
                pure .br7)
              else (do
                pure .br18))
            | e => pure e)
          | e => pure e) : Zig.MM wideLocals wideExit) with
        | .br18 => (do
          let i40 ← pure ((← get).i)
          let i41 ← pure i4.len
          let i42 ← pure (Zig.lt false i40 i41)
          match ← ((do
            if i42 then (do
              pure .br43)
            else (do
              throw (.site wideLocals 46 .outOfBounds))) : Zig.MM wideLocals wideExit) with
          | .br43 => (do
            let i48 ← Zig.callM (Zig.checkIndex i4.len i40 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i40))
            let i49 ← pure ((← get).i)
            let i50 ← pure i4.len
            let i51 ← pure (Zig.lt false i49 i50)
            match ← ((do
              if i51 then (do
                pure .br52)
              else (do
                throw (.site wideLocals 55 .outOfBounds))) : Zig.MM wideLocals wideExit) with
            | .br52 => (do
              let i57 ← Zig.callM (Zig.checkIndex i4.len i49) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i49))
              let i58 ← pure i4.len
              let i59 ← pure (Zig.lt false i17 i58)
              match ← ((do
                if i59 then (do
                  pure .br60)
                else (do
                  throw (.site wideLocals 63 .outOfBounds))) : Zig.MM wideLocals wideExit) with
              | .br60 => (do
                let i65 ← Zig.callM (Zig.checkIndex i4.len i17 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i17))
                let _i66 ← Zig.store (α := BitVec 32) 4 i57 i65
                let i67 ← pure i4.len
                let i68 ← pure (Zig.lt false i17 i67)
                match ← ((do
                  if i68 then (do
                    pure .br69)
                  else (do
                    throw (.site wideLocals 72 .outOfBounds))) : Zig.MM wideLocals wideExit) with
                | .br69 => (do
                  let i74 ← Zig.callM (Zig.checkIndex i4.len i17) >>= fun _ => Zig.callM (Zig.ptrProject i4.ptr (·.elem 4 i17))
                  let _i75 ← Zig.store (α := BitVec 32) 4 i74 i48
                  let _i76 ← modify (fun s => { s with i := i17 })
                  pure .br14)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM wideLocals wideExit) with
      | .br14 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM wideLocals wideExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def wide (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (⟨i3, p1⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := p2 })
    match ← ((do
      Zig.loop (wide.loop8 i4) wide.again8) : Zig.MM wideLocals wideExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM wideLocals wideExit).run' (default : wideLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] wide.loop8 wide

structure wrongChildLocals where
  i : BitVec 64
  c : BitVec 64
  deriving Inhabited

inductive wrongChildExit where
  | ret
  | br6
  | br14
  | br36
  | br45
  | br30 (v : Bool)
  | br23
  | br64
  | br73
  | br60
  | br86
  | br95
  | br104
  | br114
  | br8
  | rep7

def wrongChild.again7 : wrongChildExit → Bool
  | .rep7 => true
  | _ => false

def wrongChild.loop7 (i3 : Zig.Slice) : Zig.MM wrongChildLocals wrongChildExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← Zig.mul false (2 : BitVec 64) i10
    let i12 ← Zig.add false i11 (1 : BitVec 64)
    let _i13 ← modify (fun s => { s with c := i12 })
    match ← ((do
      let i15 ← pure ((← get).c)
      let i16 ← pure i3.len
      let i17 ← pure (i15)
      let i18 ← pure (i16)
      let i19 ← pure (Zig.ge false i17 i18)
      if i19 then (do
        pure .br6)
      else (do
        pure .br14)) : Zig.MM wrongChildLocals wrongChildExit) with
    | .br14 => (do
      match ← ((do
        let i24 ← pure ((← get).c)
        let i25 ← Zig.add false i24 (1 : BitVec 64)
        let i26 ← pure i3.len
        let i27 ← pure (i25)
        let i28 ← pure (i26)
        let i29 ← pure (Zig.lt false i27 i28)
        match ← ((do
          if i29 then (do
            let i32 ← pure ((← get).c)
            let i33 ← Zig.add false i32 (1 : BitVec 64)
            let i34 ← pure i3.len
            let i35 ← pure (Zig.lt false i33 i34)
            match ← ((do
              if i35 then (do
                pure .br36)
              else (do
                throw (.site wrongChildLocals 39 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
            | .br36 => (do
              let i41 ← Zig.callM (Zig.checkIndex i3.len i33 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i33))
              let i42 ← pure ((← get).c)
              let i43 ← pure i3.len
              let i44 ← pure (Zig.lt false i42 i43)
              match ← ((do
                if i44 then (do
                  pure .br45)
                else (do
                  throw (.site wrongChildLocals 48 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
              | .br45 => (do
                let i50 ← Zig.callM (Zig.checkIndex i3.len i42 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i42))
                let i51 ← pure (Zig.gt false i41 i50)
                pure (.br30 i51))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br30 false))) : Zig.MM wrongChildLocals wrongChildExit) with
        | .br30 v30 => (do
          if v30 then (do
            let i55 ← pure ((← get).c)
            let i56 ← Zig.add false i55 (1 : BitVec 64)
            let _i57 ← modify (fun s => { s with c := i56 })
            pure .br23)
          else (do
            pure .br23))
        | e => pure e) : Zig.MM wrongChildLocals wrongChildExit) with
      | .br23 => (do
        match ← ((do
          let i61 ← pure ((← get).c)
          let i62 ← pure i3.len
          let i63 ← pure (Zig.lt false i61 i62)
          match ← ((do
            if i63 then (do
              pure .br64)
            else (do
              throw (.site wrongChildLocals 67 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
          | .br64 => (do
            let i69 ← Zig.callM (Zig.checkIndex i3.len i61 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i61))
            let i70 ← pure ((← get).i)
            let i71 ← pure i3.len
            let i72 ← pure (Zig.lt false i70 i71)
            match ← ((do
              if i72 then (do
                pure .br73)
              else (do
                throw (.site wrongChildLocals 76 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
            | .br73 => (do
              let i78 ← Zig.callM (Zig.checkIndex i3.len i70 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i70))
              let i79 ← pure (Zig.ge false i69 i78)
              if i79 then (do
                pure .br6)
              else (do
                pure .br60))
            | e => pure e)
          | e => pure e) : Zig.MM wrongChildLocals wrongChildExit) with
        | .br60 => (do
          let i83 ← pure ((← get).i)
          let i84 ← pure i3.len
          let i85 ← pure (Zig.lt false i83 i84)
          match ← ((do
            if i85 then (do
              pure .br86)
            else (do
              throw (.site wrongChildLocals 89 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
          | .br86 => (do
            let i91 ← Zig.callM (Zig.checkIndex i3.len i83 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i83))
            let i92 ← pure ((← get).i)
            let i93 ← pure i3.len
            let i94 ← pure (Zig.lt false i92 i93)
            match ← ((do
              if i94 then (do
                pure .br95)
              else (do
                throw (.site wrongChildLocals 98 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
            | .br95 => (do
              let i100 ← Zig.callM (Zig.checkIndex i3.len i92) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i92))
              let i101 ← pure ((← get).c)
              let i102 ← pure i3.len
              let i103 ← pure (Zig.lt false i101 i102)
              match ← ((do
                if i103 then (do
                  pure .br104)
                else (do
                  throw (.site wrongChildLocals 107 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
              | .br104 => (do
                let i109 ← Zig.callM (Zig.checkIndex i3.len i101 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i101))
                let _i110 ← Zig.store (α := BitVec 32) 4 i100 i109
                let i111 ← pure ((← get).c)
                let i112 ← pure i3.len
                let i113 ← pure (Zig.lt false i111 i112)
                match ← ((do
                  if i113 then (do
                    pure .br114)
                  else (do
                    throw (.site wrongChildLocals 117 .outOfBounds))) : Zig.MM wrongChildLocals wrongChildExit) with
                | .br114 => (do
                  let i119 ← Zig.callM (Zig.checkIndex i3.len i111) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 4 i111))
                  let _i120 ← Zig.store (α := BitVec 32) 4 i119 i91
                  let i121 ← pure ((← get).c)
                  let _i122 ← modify (fun s => { s with i := i121 })
                  pure .br8)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM wrongChildLocals wrongChildExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def wrongChild (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (⟨i2, p1⟩ : Zig.Slice)
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (wrongChild.loop7 i3) wrongChild.again7) : Zig.MM wrongChildLocals wrongChildExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM wrongChildLocals wrongChildExit).run' (default : wrongChildLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] wrongChild.loop7 wrongChild

end Sift