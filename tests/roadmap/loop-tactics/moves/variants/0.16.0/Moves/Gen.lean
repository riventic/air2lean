-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Moves

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure balancedLocals where
  «open» : Zig.Ptr
  depth : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive balancedExit where
  | ret (v : Bool)
  | br2
  | br30
  | br38 (v : Bool)
  | br46
  | br36
  | br57
  | br70
  | br77 (v : Bool)
  | br67
  | br88
  | br95 (v : Bool)
  | br85
  | br26
  | br19
  | br17
  | rep18

def balanced.again18 : balancedExit → Bool
  | .rep18 => true
  | _ => false

def balanced.loop18 (i10 : Zig.Slice) (i11 : Zig.Ptr) : Zig.MM balancedLocals balancedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i20 ← pure ((← get).i)
    let i21 ← pure i10.len
    let i22 ← pure (i20)
    let i23 ← pure (i21)
    let i24 ← pure (Zig.lt false i22 i23)
    if i24 then (do
      match ← ((do
        let i27 ← pure ((← get).i)
        let i28 ← pure i10.len
        let i29 ← pure (Zig.lt false i27 i28)
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site balancedLocals 33 .outOfBounds))) : Zig.MM balancedLocals balancedExit) with
        | .br30 => (do
          let i35 ← Zig.callM (Zig.checkIndex i10.len i27 >>= fun _ => Zig.load (BitVec 8) 1 (i10.ptr.elem 1 i27))
          match ← ((do
            let i37 ← pure (i35 == (40 : BitVec 8))
            match ← ((do
              if i37 then (do
                pure (.br38 true))
              else (do
                let i41 ← pure (i35 == (91 : BitVec 8))
                pure (.br38 i41))) : Zig.MM balancedLocals balancedExit) with
            | .br38 v38 => (do
              if v38 then (do
                let i44 ← pure ((← get).depth)
                let i45 ← pure (Zig.lt false i44 (32 : BitVec 64))
                match ← ((do
                  if i45 then (do
                    pure .br46)
                  else (do
                    throw (.site balancedLocals 49 .outOfBounds))) : Zig.MM balancedLocals balancedExit) with
                | .br46 => (do
                  let i51 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i44) >>= fun _ => Zig.callM (Zig.ptrProject i11 (·.elem 1 i44))
                  let _i52 ← Zig.store (α := BitVec 8) 1 i51 i35
                  let i53 ← pure ((← get).depth)
                  let i54 ← Zig.add false i53 (1 : BitVec 64)
                  let _i55 ← modify (fun s => { s with depth := i54 })
                  pure .br36)
                | e => pure e)
              else (do
                match ← ((do
                  let i58 ← pure ((← get).depth)
                  let i59 ← pure (i58)
                  let i60 ← pure (i59 == (0 : BitVec 64))
                  if i60 then (do
                    pure (.ret false))
                  else (do
                    pure .br57)) : Zig.MM balancedLocals balancedExit) with
                | .br57 => (do
                  let i64 ← pure ((← get).depth)
                  let i65 ← Zig.sub false i64 (1 : BitVec 64)
                  let _i66 ← modify (fun s => { s with depth := i65 })
                  match ← ((do
                    let i68 ← pure ((← get).depth)
                    let i69 ← pure (Zig.lt false i68 (32 : BitVec 64))
                    match ← ((do
                      if i69 then (do
                        pure .br70)
                      else (do
                        throw (.site balancedLocals 73 .outOfBounds))) : Zig.MM balancedLocals balancedExit) with
                    | .br70 => (do
                      let i75 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i68 >>= fun _ => Zig.load (BitVec 8) 1 (i11.elem 1 i68))
                      let i76 ← pure (i75 == (40 : BitVec 8))
                      match ← ((do
                        if i76 then (do
                          let i79 ← pure (i35 != (41 : BitVec 8))
                          pure (.br77 i79))
                        else (do
                          pure (.br77 false))) : Zig.MM balancedLocals balancedExit) with
                      | .br77 v77 => (do
                        if v77 then (do
                          pure (.ret false))
                        else (do
                          pure .br67))
                      | e => pure e)
                    | e => pure e) : Zig.MM balancedLocals balancedExit) with
                  | .br67 => (do
                    match ← ((do
                      let i86 ← pure ((← get).depth)
                      let i87 ← pure (Zig.lt false i86 (32 : BitVec 64))
                      match ← ((do
                        if i87 then (do
                          pure .br88)
                        else (do
                          throw (.site balancedLocals 91 .outOfBounds))) : Zig.MM balancedLocals balancedExit) with
                      | .br88 => (do
                        let i93 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i86 >>= fun _ => Zig.load (BitVec 8) 1 (i11.elem 1 i86))
                        let i94 ← pure (i93 == (91 : BitVec 8))
                        match ← ((do
                          if i94 then (do
                            let i97 ← pure (i35 != (93 : BitVec 8))
                            pure (.br95 i97))
                          else (do
                            pure (.br95 false))) : Zig.MM balancedLocals balancedExit) with
                        | .br95 v95 => (do
                          if v95 then (do
                            pure (.ret false))
                          else (do
                            pure .br85))
                        | e => pure e)
                      | e => pure e) : Zig.MM balancedLocals balancedExit) with
                    | .br85 => (do
                      pure .br36)
                    | e => pure e)
                  | e => pure e)
                | e => pure e))
            | e => pure e) : Zig.MM balancedLocals balancedExit) with
          | .br36 => (do
            pure .br26)
          | e => pure e)
        | e => pure e) : Zig.MM balancedLocals balancedExit) with
      | .br26 => (do
        let i105 ← pure ((← get).i)
        let i106 ← Zig.add false i105 (1 : BitVec 64)
        let _i107 ← modify (fun s => { s with i := i106 })
        pure .br19)
      | e => pure e)
    else (do
      pure .br17)) : Zig.MM balancedLocals balancedExit) with
  | .br19 => (do
    pure .rep18)
  | e => pure e

def balanced (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Bool) := do
  let s11 ← Zig.allocStack 32 1
  let e ← ((do
    match ← ((do
      let i3 ← pure (p1)
      let i4 ← pure (Zig.gt false i3 (32 : BitVec 64))
      if i4 then (do
        pure (.ret false))
      else (do
        pure .br2)) : Zig.MM balancedLocals balancedExit) with
    | .br2 => (do
      let i8 ← pure p0
      let i9 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
      let i10 ← pure (⟨i8, i9⟩ : Zig.Slice)
      let i11 ← pure (← get).«open»
      let _i12 ← Zig.storeUndef (Vector (BitVec 8) 32) 1 i11
      let _i14 ← modify (fun s => { s with depth := (0 : BitVec 64) })
      let _i16 ← modify (fun s => { s with i := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (balanced.loop18 i10 i11) balanced.again18) : Zig.MM balancedLocals balancedExit) with
      | .br17 => (do
        let i111 ← pure ((← get).depth)
        let i112 ← pure (i111)
        let i113 ← pure (i112 == (0 : BitVec 64))
        pure (.ret i113))
      | e => pure e)
    | e => pure e) : Zig.MM balancedLocals balancedExit).run' { (default : balancedLocals) with «open» := s11 }
  Zig.free s11
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] balanced.loop18 balanced

structure blindLocals where
  top : BitVec 64
  sum : BitVec 32
  deriving Inhabited

inductive blindExit where
  | ret (v : BitVec 32)
  | br23
  | br11
  | br9
  | rep10

def blind.again10 : blindExit → Bool
  | .rep10 => true
  | _ => false

def blind.loop10 (i4 : Zig.Slice) : Zig.MM blindLocals blindExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).sum)
    let i13 ← pure (Zig.lt false i12 (100 : BitVec 32))
    if i13 then (do
      let i15 ← pure ((← get).top)
      let i16 ← Zig.sub false i15 (1 : BitVec 64)
      let _i17 ← modify (fun s => { s with top := i16 })
      let i18 ← pure ((← get).sum)
      let i19 ← pure (Zig.mulWrap i18 (31 : BitVec 32))
      let i20 ← pure ((← get).top)
      let i21 ← pure i4.len
      let i22 ← pure (Zig.lt false i20 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site blindLocals 26 .outOfBounds))) : Zig.MM blindLocals blindExit) with
      | .br23 => (do
        let i28 ← Zig.callM (Zig.checkIndex i4.len i20 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i20))
        let i29 ← pure (Zig.addWrap i19 i28)
        let _i30 ← modify (fun s => { s with sum := i29 })
        pure .br11)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM blindLocals blindExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def blind (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with top := p1 })
    let _i8 ← modify (fun s => { s with sum := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (blind.loop10 i4) blind.again10) : Zig.MM blindLocals blindExit) with
    | .br9 => (do
      let i34 ← pure ((← get).sum)
      pure (.ret i34))
    | e => pure e) : Zig.MM blindLocals blindExit).run' (default : blindLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] blind.loop10 blind

structure heapedLocals where
  n : BitVec 64
  k : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive heapedExit where
  | ret (v : BitVec 64)
  | br26
  | br35
  | br63
  | br71
  | br48
  | br59
  | br85
  | br94
  | br102
  | br111
  | br55
  | br50
  | br22
  | br15
  | br13
  | rep49
  | rep14

def heaped.again49 : heapedExit → Bool
  | .rep49 => true
  | _ => false

def heaped.again14 : heapedExit → Bool
  | .rep14 => true
  | _ => false

def heaped.loop49 (i8 : Zig.Slice) : Zig.MM heapedLocals heapedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i51 ← pure ((← get).i)
    let i52 ← pure (i51)
    let i53 ← pure (Zig.gt false i52 (0 : BitVec 64))
    if i53 then (do
      match ← ((do
        let i56 ← pure ((← get).i)
        let i57 ← Zig.sub false i56 (1 : BitVec 64)
        let i58 ← Zig.divTrunc false i57 (2 : BitVec 64)
        match ← ((do
          let i60 ← pure ((← get).i)
          let i61 ← pure i8.len
          let i62 ← pure (Zig.lt false i60 i61)
          match ← ((do
            if i62 then (do
              pure .br63)
            else (do
              throw (.site heapedLocals 66 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
          | .br63 => (do
            let i68 ← Zig.callM (Zig.checkIndex i8.len i60 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i60))
            let i69 ← pure i8.len
            let i70 ← pure (Zig.lt false i58 i69)
            match ← ((do
              if i70 then (do
                pure .br71)
              else (do
                throw (.site heapedLocals 74 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
            | .br71 => (do
              let i76 ← Zig.callM (Zig.checkIndex i8.len i58 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i58))
              let i77 ← pure (Zig.gt false i68 i76)
              let i78 ← pure (!i77)
              if i78 then (do
                pure .br48)
              else (do
                pure .br59))
            | e => pure e)
          | e => pure e) : Zig.MM heapedLocals heapedExit) with
        | .br59 => (do
          let i82 ← pure ((← get).i)
          let i83 ← pure i8.len
          let i84 ← pure (Zig.lt false i82 i83)
          match ← ((do
            if i84 then (do
              pure .br85)
            else (do
              throw (.site heapedLocals 88 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
          | .br85 => (do
            let i90 ← Zig.callM (Zig.checkIndex i8.len i82 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i82))
            let i91 ← pure ((← get).i)
            let i92 ← pure i8.len
            let i93 ← pure (Zig.lt false i91 i92)
            match ← ((do
              if i93 then (do
                pure .br94)
              else (do
                throw (.site heapedLocals 97 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
            | .br94 => (do
              let i99 ← Zig.callM (Zig.checkIndex i8.len i91) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i91))
              let i100 ← pure i8.len
              let i101 ← pure (Zig.lt false i58 i100)
              match ← ((do
                if i101 then (do
                  pure .br102)
                else (do
                  throw (.site heapedLocals 105 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
              | .br102 => (do
                let i107 ← Zig.callM (Zig.checkIndex i8.len i58 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i58))
                let _i108 ← Zig.store (α := BitVec 32) 4 i99 i107
                let i109 ← pure i8.len
                let i110 ← pure (Zig.lt false i58 i109)
                match ← ((do
                  if i110 then (do
                    pure .br111)
                  else (do
                    throw (.site heapedLocals 114 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
                | .br111 => (do
                  let i116 ← Zig.callM (Zig.checkIndex i8.len i58) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i58))
                  let _i117 ← Zig.store (α := BitVec 32) 4 i116 i90
                  let _i118 ← modify (fun s => { s with i := i58 })
                  pure .br55)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM heapedLocals heapedExit) with
      | .br55 => (do
        pure .br50)
      | e => pure e)
    else (do
      pure .br48)) : Zig.MM heapedLocals heapedExit) with
  | .br50 => (do
    pure .rep49)
  | e => pure e

def heaped.loop14 (i5 : Zig.Slice) (i8 : Zig.Slice) : Zig.MM heapedLocals heapedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i16 ← pure ((← get).k)
    let i17 ← pure i5.len
    let i18 ← pure (i16)
    let i19 ← pure (i17)
    let i20 ← pure (Zig.lt false i18 i19)
    if i20 then (do
      match ← ((do
        let i23 ← pure ((← get).n)
        let i24 ← pure i8.len
        let i25 ← pure (Zig.lt false i23 i24)
        match ← ((do
          if i25 then (do
            pure .br26)
          else (do
            throw (.site heapedLocals 29 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
        | .br26 => (do
          let i31 ← Zig.callM (Zig.checkIndex i8.len i23) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i23))
          let i32 ← pure ((← get).k)
          let i33 ← pure i5.len
          let i34 ← pure (Zig.lt false i32 i33)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site heapedLocals 38 .outOfBounds))) : Zig.MM heapedLocals heapedExit) with
          | .br35 => (do
            let i40 ← Zig.callM (Zig.checkIndex i5.len i32 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i32))
            let _i41 ← Zig.store (α := BitVec 32) 4 i31 i40
            let i43 ← pure ((← get).n)
            let _i44 ← modify (fun s => { s with i := i43 })
            let i45 ← pure ((← get).n)
            let i46 ← Zig.add false i45 (1 : BitVec 64)
            let _i47 ← modify (fun s => { s with n := i46 })
            match ← ((do
              Zig.loop (heaped.loop49 i8) heaped.again49) : Zig.MM heapedLocals heapedExit) with
            | .br48 => (do
              pure .br22)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM heapedLocals heapedExit) with
      | .br22 => (do
        let i124 ← pure ((← get).k)
        let i125 ← Zig.add false i124 (1 : BitVec 64)
        let _i126 ← modify (fun s => { s with k := i125 })
        pure .br15)
      | e => pure e)
    else (do
      pure .br13)) : Zig.MM heapedLocals heapedExit) with
  | .br15 => (do
    pure .rep14)
  | e => pure e

def heaped (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let i6 ← pure p2
    let i7 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let _i10 ← modify (fun s => { s with n := (0 : BitVec 64) })
    let _i12 ← modify (fun s => { s with k := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (heaped.loop14 i5 i8) heaped.again14) : Zig.MM heapedLocals heapedExit) with
    | .br13 => (do
      let i130 ← pure ((← get).n)
      pure (.ret i130))
    | e => pure e) : Zig.MM heapedLocals heapedExit).run' (default : heapedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heaped.loop49 heaped.loop14 heaped

structure rankedLocals where
  heap : Zig.Ptr
  n : BitVec 64
  k : BitVec 64
  i : BitVec 64
  sum : BitVec 32
  i_air2lean1 : BitVec 64
  m : BitVec 64
  deriving Inhabited

inductive rankedExit where
  | ret (v : BitVec 32)
  | br2
  | br29
  | br38
  | br65
  | br72
  | br51
  | br62
  | br85
  | br93
  | br100
  | br58
  | br53
  | br26
  | br19
  | br17
  | br132
  | br144
  | br171
  | br179
  | br168 (v : Bool)
  | br163
  | br200
  | br208
  | br197 (v : Bool)
  | br192
  | br153
  | br221
  | br232
  | br240
  | br248
  | br257
  | br155
  | br130
  | br125
  | br123
  | rep52
  | rep18
  | rep154
  | rep124

def ranked.again154 : rankedExit → Bool
  | .rep154 => true
  | _ => false

def ranked.again124 : rankedExit → Bool
  | .rep124 => true
  | _ => false

def ranked.again52 : rankedExit → Bool
  | .rep52 => true
  | _ => false

def ranked.again18 : rankedExit → Bool
  | .rep18 => true
  | _ => false

def ranked.loop154 (i11 : Zig.Ptr) : Zig.MM rankedLocals rankedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i156 ← pure ((← get).i_air2lean1)
    let i157 ← Zig.mul false (2 : BitVec 64) i156
    let i158 ← Zig.add false i157 (1 : BitVec 64)
    let i159 ← Zig.add false i158 (1 : BitVec 64)
    let i161 ← pure ((← get).i_air2lean1)
    let _i162 ← modify (fun s => { s with m := i161 })
    match ← ((do
      let i164 ← pure ((← get).n)
      let i165 ← pure (i158)
      let i166 ← pure (i164)
      let i167 ← pure (Zig.lt false i165 i166)
      match ← ((do
        if i167 then (do
          let i170 ← pure (Zig.lt false i158 (32 : BitVec 64))
          match ← ((do
            if i170 then (do
              pure .br171)
            else (do
              throw (.site rankedLocals 174 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br171 => (do
            let i176 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i158 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i158))
            let i177 ← pure ((← get).m)
            let i178 ← pure (Zig.lt false i177 (32 : BitVec 64))
            match ← ((do
              if i178 then (do
                pure .br179)
              else (do
                throw (.site rankedLocals 182 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br179 => (do
              let i184 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i177 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i177))
              let i185 ← pure (Zig.gt false i176 i184)
              pure (.br168 i185))
            | e => pure e)
          | e => pure e)
        else (do
          pure (.br168 false))) : Zig.MM rankedLocals rankedExit) with
      | .br168 v168 => (do
        if v168 then (do
          let _i189 ← modify (fun s => { s with m := i158 })
          pure .br163)
        else (do
          pure .br163))
      | e => pure e) : Zig.MM rankedLocals rankedExit) with
    | .br163 => (do
      match ← ((do
        let i193 ← pure ((← get).n)
        let i194 ← pure (i159)
        let i195 ← pure (i193)
        let i196 ← pure (Zig.lt false i194 i195)
        match ← ((do
          if i196 then (do
            let i199 ← pure (Zig.lt false i159 (32 : BitVec 64))
            match ← ((do
              if i199 then (do
                pure .br200)
              else (do
                throw (.site rankedLocals 203 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br200 => (do
              let i205 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i159 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i159))
              let i206 ← pure ((← get).m)
              let i207 ← pure (Zig.lt false i206 (32 : BitVec 64))
              match ← ((do
                if i207 then (do
                  pure .br208)
                else (do
                  throw (.site rankedLocals 211 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
              | .br208 => (do
                let i213 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i206 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i206))
                let i214 ← pure (Zig.gt false i205 i213)
                pure (.br197 i214))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br197 false))) : Zig.MM rankedLocals rankedExit) with
        | .br197 v197 => (do
          if v197 then (do
            let _i218 ← modify (fun s => { s with m := i159 })
            pure .br192)
          else (do
            pure .br192))
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br192 => (do
        match ← ((do
          let i222 ← pure ((← get).m)
          let i223 ← pure ((← get).i_air2lean1)
          let i224 ← pure (i222)
          let i225 ← pure (i223)
          let i226 ← pure (i224 == i225)
          if i226 then (do
            pure .br153)
          else (do
            pure .br221)) : Zig.MM rankedLocals rankedExit) with
        | .br221 => (do
          let i230 ← pure ((← get).i_air2lean1)
          let i231 ← pure (Zig.lt false i230 (32 : BitVec 64))
          match ← ((do
            if i231 then (do
              pure .br232)
            else (do
              throw (.site rankedLocals 235 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br232 => (do
            let i237 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i230 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i230))
            let i238 ← pure ((← get).i_air2lean1)
            let i239 ← pure (Zig.lt false i238 (32 : BitVec 64))
            match ← ((do
              if i239 then (do
                pure .br240)
              else (do
                throw (.site rankedLocals 243 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br240 => (do
              let i245 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i238) >>= fun _ => Zig.callM (Zig.ptrProject i11 (·.elem 4 i238))
              let i246 ← pure ((← get).m)
              let i247 ← pure (Zig.lt false i246 (32 : BitVec 64))
              match ← ((do
                if i247 then (do
                  pure .br248)
                else (do
                  throw (.site rankedLocals 251 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
              | .br248 => (do
                let i253 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i246 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i246))
                let _i254 ← Zig.store (α := BitVec 32) 4 i245 i253
                let i255 ← pure ((← get).m)
                let i256 ← pure (Zig.lt false i255 (32 : BitVec 64))
                match ← ((do
                  if i256 then (do
                    pure .br257)
                  else (do
                    throw (.site rankedLocals 260 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
                | .br257 => (do
                  let i262 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i255) >>= fun _ => Zig.callM (Zig.ptrProject i11 (·.elem 4 i255))
                  let _i263 ← Zig.store (α := BitVec 32) 4 i262 i237
                  let i264 ← pure ((← get).m)
                  let _i265 ← modify (fun s => { s with i_air2lean1 := i264 })
                  pure .br155)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM rankedLocals rankedExit) with
  | .br155 => (do
    pure .rep154)
  | e => pure e

def ranked.loop124 (i11 : Zig.Ptr) : Zig.MM rankedLocals rankedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i126 ← pure ((← get).n)
    let i127 ← pure (i126)
    let i128 ← pure (Zig.gt false i127 (0 : BitVec 64))
    if i128 then (do
      match ← ((do
        let i131 ← Zig.callM (Zig.load (BitVec 32) 4 (i11.elem 4 (0 : BitVec 64)))
        match ← ((do
          let i133 ← pure (i131 == (0 : BitVec 32))
          if i133 then (do
            let i135 ← pure ((← get).sum)
            pure (.ret i135))
          else (do
            pure .br132)) : Zig.MM rankedLocals rankedExit) with
        | .br132 => (do
          let i138 ← pure ((← get).n)
          let i139 ← Zig.sub false i138 (1 : BitVec 64)
          let _i140 ← modify (fun s => { s with n := i139 })
          let i141 ← pure i11
          let i142 ← pure ((← get).n)
          let i143 ← pure (Zig.lt false i142 (32 : BitVec 64))
          match ← ((do
            if i143 then (do
              pure .br144)
            else (do
              throw (.site rankedLocals 147 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br144 => (do
            let i149 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i142 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i142))
            let _i150 ← Zig.store (α := BitVec 32) 4 i141 i149
            let _i152 ← modify (fun s => { s with i_air2lean1 := (0 : BitVec 64) })
            match ← ((do
              Zig.loop (ranked.loop154 i11) ranked.again154) : Zig.MM rankedLocals rankedExit) with
            | .br153 => (do
              let i268 ← pure ((← get).sum)
              let i269 ← pure (Zig.mulWrap i268 (31 : BitVec 32))
              let i270 ← pure (Zig.addWrap i269 i131)
              let _i271 ← modify (fun s => { s with sum := i270 })
              pure .br130)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br130 => (do
        pure .br125)
      | e => pure e)
    else (do
      pure .br123)) : Zig.MM rankedLocals rankedExit) with
  | .br125 => (do
    pure .rep124)
  | e => pure e

def ranked.loop52 (i11 : Zig.Ptr) : Zig.MM rankedLocals rankedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i54 ← pure ((← get).i)
    let i55 ← pure (i54)
    let i56 ← pure (Zig.gt false i55 (0 : BitVec 64))
    if i56 then (do
      match ← ((do
        let i59 ← pure ((← get).i)
        let i60 ← Zig.sub false i59 (1 : BitVec 64)
        let i61 ← Zig.divTrunc false i60 (2 : BitVec 64)
        match ← ((do
          let i63 ← pure ((← get).i)
          let i64 ← pure (Zig.lt false i63 (32 : BitVec 64))
          match ← ((do
            if i64 then (do
              pure .br65)
            else (do
              throw (.site rankedLocals 68 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br65 => (do
            let i70 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i63 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i63))
            let i71 ← pure (Zig.lt false i61 (32 : BitVec 64))
            match ← ((do
              if i71 then (do
                pure .br72)
              else (do
                throw (.site rankedLocals 75 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br72 => (do
              let i77 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i61 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i61))
              let i78 ← pure (Zig.gt false i70 i77)
              let i79 ← pure (!i78)
              if i79 then (do
                pure .br51)
              else (do
                pure .br62))
            | e => pure e)
          | e => pure e) : Zig.MM rankedLocals rankedExit) with
        | .br62 => (do
          let i83 ← pure ((← get).i)
          let i84 ← pure (Zig.lt false i83 (32 : BitVec 64))
          match ← ((do
            if i84 then (do
              pure .br85)
            else (do
              throw (.site rankedLocals 88 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br85 => (do
            let i90 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i83 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i83))
            let i91 ← pure ((← get).i)
            let i92 ← pure (Zig.lt false i91 (32 : BitVec 64))
            match ← ((do
              if i92 then (do
                pure .br93)
              else (do
                throw (.site rankedLocals 96 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br93 => (do
              let i98 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i91) >>= fun _ => Zig.callM (Zig.ptrProject i11 (·.elem 4 i91))
              let i99 ← pure (Zig.lt false i61 (32 : BitVec 64))
              match ← ((do
                if i99 then (do
                  pure .br100)
                else (do
                  throw (.site rankedLocals 103 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
              | .br100 => (do
                let i105 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i61 >>= fun _ => Zig.load (BitVec 32) 4 (i11.elem 4 i61))
                let _i106 ← Zig.store (α := BitVec 32) 4 i98 i105
                let i107 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i61) >>= fun _ => Zig.callM (Zig.ptrProject i11 (·.elem 4 i61))
                let _i108 ← Zig.store (α := BitVec 32) 4 i107 i90
                let _i109 ← modify (fun s => { s with i := i61 })
                pure .br58)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br58 => (do
        pure .br53)
      | e => pure e)
    else (do
      pure .br51)) : Zig.MM rankedLocals rankedExit) with
  | .br53 => (do
    pure .rep52)
  | e => pure e

def ranked.loop18 (i10 : Zig.Slice) (i11 : Zig.Ptr) : Zig.MM rankedLocals rankedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i20 ← pure ((← get).k)
    let i21 ← pure i10.len
    let i22 ← pure (i20)
    let i23 ← pure (i21)
    let i24 ← pure (Zig.lt false i22 i23)
    if i24 then (do
      match ← ((do
        let i27 ← pure ((← get).n)
        let i28 ← pure (Zig.lt false i27 (32 : BitVec 64))
        match ← ((do
          if i28 then (do
            pure .br29)
          else (do
            throw (.site rankedLocals 32 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
        | .br29 => (do
          let i34 ← Zig.callM (Zig.checkIndex (32 : BitVec 64) i27) >>= fun _ => Zig.callM (Zig.ptrProject i11 (·.elem 4 i27))
          let i35 ← pure ((← get).k)
          let i36 ← pure i10.len
          let i37 ← pure (Zig.lt false i35 i36)
          match ← ((do
            if i37 then (do
              pure .br38)
            else (do
              throw (.site rankedLocals 41 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br38 => (do
            let i43 ← Zig.callM (Zig.checkIndex i10.len i35 >>= fun _ => Zig.load (BitVec 32) 4 (i10.ptr.elem 4 i35))
            let _i44 ← Zig.store (α := BitVec 32) 4 i34 i43
            let i46 ← pure ((← get).n)
            let _i47 ← modify (fun s => { s with i := i46 })
            let i48 ← pure ((← get).n)
            let i49 ← Zig.add false i48 (1 : BitVec 64)
            let _i50 ← modify (fun s => { s with n := i49 })
            match ← ((do
              Zig.loop (ranked.loop52 i11) ranked.again52) : Zig.MM rankedLocals rankedExit) with
            | .br51 => (do
              pure .br26)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br26 => (do
        let i115 ← pure ((← get).k)
        let i116 ← Zig.add false i115 (1 : BitVec 64)
        let _i117 ← modify (fun s => { s with k := i116 })
        pure .br19)
      | e => pure e)
    else (do
      pure .br17)) : Zig.MM rankedLocals rankedExit) with
  | .br19 => (do
    pure .rep18)
  | e => pure e

def ranked (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let s11 ← Zig.allocStack 128 4
  let e ← ((do
    match ← ((do
      let i3 ← pure (p1)
      let i4 ← pure (Zig.gt false i3 (32 : BitVec 64))
      if i4 then (do
        pure (.ret (0 : BitVec 32)))
      else (do
        pure .br2)) : Zig.MM rankedLocals rankedExit) with
    | .br2 => (do
      let i8 ← pure p0
      let i9 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
      let i10 ← pure (⟨i8, i9⟩ : Zig.Slice)
      let i11 ← pure (← get).heap
      let _i12 ← Zig.storeUndef (Vector (BitVec 32) 32) 4 i11
      let _i14 ← modify (fun s => { s with n := (0 : BitVec 64) })
      let _i16 ← modify (fun s => { s with k := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (ranked.loop18 i10 i11) ranked.again18) : Zig.MM rankedLocals rankedExit) with
      | .br17 => (do
        let _i122 ← modify (fun s => { s with sum := (0 : BitVec 32) })
        match ← ((do
          Zig.loop (ranked.loop124 i11) ranked.again124) : Zig.MM rankedLocals rankedExit) with
        | .br123 => (do
          let i276 ← pure ((← get).sum)
          pure (.ret i276))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM rankedLocals rankedExit).run' { (default : rankedLocals) with heap := s11 }
  Zig.free s11
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] ranked.loop154 ranked.loop124 ranked.loop52 ranked.loop18 ranked

structure skewedLocals where
  top : BitVec 64
  sum : BitVec 32
  deriving Inhabited

inductive skewedExit where
  | ret (v : BitVec 32)
  | br24
  | br11
  | br9
  | rep10

def skewed.again10 : skewedExit → Bool
  | .rep10 => true
  | _ => false

def skewed.loop10 (i4 : Zig.Slice) : Zig.MM skewedLocals skewedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).top)
    let i13 ← pure (i12)
    let i14 ← pure (Zig.gt false i13 (0 : BitVec 64))
    if i14 then (do
      let i16 ← pure ((← get).top)
      let i17 ← Zig.sub false i16 (1 : BitVec 64)
      let _i18 ← modify (fun s => { s with top := i17 })
      let i19 ← pure ((← get).sum)
      let i20 ← pure (Zig.mulWrap i19 (33 : BitVec 32))
      let i21 ← pure ((← get).top)
      let i22 ← pure i4.len
      let i23 ← pure (Zig.lt false i21 i22)
      match ← ((do
        if i23 then (do
          pure .br24)
        else (do
          throw (.site skewedLocals 27 .outOfBounds))) : Zig.MM skewedLocals skewedExit) with
      | .br24 => (do
        let i29 ← Zig.callM (Zig.checkIndex i4.len i21 >>= fun _ => Zig.load (BitVec 32) 4 (i4.ptr.elem 4 i21))
        let i30 ← pure (Zig.addWrap i20 i29)
        let _i31 ← modify (fun s => { s with sum := i30 })
        pure .br11)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM skewedLocals skewedExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def skewed (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with top := p1 })
    let _i8 ← modify (fun s => { s with sum := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (skewed.loop10 i4) skewed.again10) : Zig.MM skewedLocals skewedExit) with
    | .br9 => (do
      let i35 ← pure ((← get).sum)
      pure (.ret i35))
    | e => pure e) : Zig.MM skewedLocals skewedExit).run' (default : skewedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] skewed.loop10 skewed

structure twiceLocals where
  top : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive twiceExit where
  | ret (v : BitVec 64)
  | br26
  | br35
  | br46
  | br55
  | br16
  | br14
  | rep15

def twice.again15 : twiceExit → Bool
  | .rep15 => true
  | _ => false

def twice.loop15 (i6 : Zig.Slice) (i9 : Zig.Slice) : Zig.MM twiceLocals twiceExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i17 ← pure ((← get).i)
    let i18 ← pure i6.len
    let i19 ← pure (i17)
    let i20 ← pure (i18)
    let i21 ← pure (Zig.lt false i19 i20)
    if i21 then (do
      let i23 ← pure ((← get).top)
      let i24 ← pure i9.len
      let i25 ← pure (Zig.lt false i23 i24)
      match ← ((do
        if i25 then (do
          pure .br26)
        else (do
          throw (.site twiceLocals 29 .outOfBounds))) : Zig.MM twiceLocals twiceExit) with
      | .br26 => (do
        let i31 ← Zig.callM (Zig.checkIndex i9.len i23) >>= fun _ => Zig.callM (Zig.ptrProject i9.ptr (·.elem 4 i23))
        let i32 ← pure ((← get).i)
        let i33 ← pure i6.len
        let i34 ← pure (Zig.lt false i32 i33)
        match ← ((do
          if i34 then (do
            pure .br35)
          else (do
            throw (.site twiceLocals 38 .outOfBounds))) : Zig.MM twiceLocals twiceExit) with
        | .br35 => (do
          let i40 ← Zig.callM (Zig.checkIndex i6.len i32 >>= fun _ => Zig.load (BitVec 32) 4 (i6.ptr.elem 4 i32))
          let _i41 ← Zig.store (α := BitVec 32) 4 i31 i40
          let i42 ← pure ((← get).top)
          let i43 ← Zig.add false i42 (1 : BitVec 64)
          let i44 ← pure i9.len
          let i45 ← pure (Zig.lt false i43 i44)
          match ← ((do
            if i45 then (do
              pure .br46)
            else (do
              throw (.site twiceLocals 49 .outOfBounds))) : Zig.MM twiceLocals twiceExit) with
          | .br46 => (do
            let i51 ← Zig.callM (Zig.checkIndex i9.len i43) >>= fun _ => Zig.callM (Zig.ptrProject i9.ptr (·.elem 4 i43))
            let i52 ← pure ((← get).i)
            let i53 ← pure i6.len
            let i54 ← pure (Zig.lt false i52 i53)
            match ← ((do
              if i54 then (do
                pure .br55)
              else (do
                throw (.site twiceLocals 58 .outOfBounds))) : Zig.MM twiceLocals twiceExit) with
            | .br55 => (do
              let i60 ← Zig.callM (Zig.checkIndex i6.len i52 >>= fun _ => Zig.load (BitVec 32) 4 (i6.ptr.elem 4 i52))
              let _i61 ← Zig.store (α := BitVec 32) 4 i51 i60
              let i62 ← pure ((← get).top)
              let i63 ← Zig.add false i62 (2 : BitVec 64)
              let _i64 ← modify (fun s => { s with top := i63 })
              let i65 ← pure ((← get).i)
              let i66 ← Zig.add false i65 (1 : BitVec 64)
              let _i67 ← modify (fun s => { s with i := i66 })
              pure .br16)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br14)) : Zig.MM twiceLocals twiceExit) with
  | .br16 => (do
    pure .rep15)
  | e => pure e

def twice (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.Ptr) (p3 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i4 ← pure p0
    let i5 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
    let i7 ← pure p2
    let i8 ← Zig.sub false p3 (0 : BitVec 64) (safe := false)
    let i9 ← pure (⟨i7, i8⟩ : Zig.Slice)
    let _i11 ← modify (fun s => { s with top := (0 : BitVec 64) })
    let _i13 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (twice.loop15 i6 i9) twice.again15) : Zig.MM twiceLocals twiceExit) with
    | .br14 => (do
      let i71 ← pure ((← get).top)
      pure (.ret i71))
    | e => pure e) : Zig.MM twiceLocals twiceExit).run' (default : twiceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] twice.loop15 twice

structure unloadLocals where
  top : BitVec 64
  deriving Inhabited

inductive unloadExit where
  | ret
  | br23
  | br10
  | br8
  | rep9

def unload.again9 : unloadExit → Bool
  | .rep9 => true
  | _ => false

def unload.loop9 (p2 : Zig.Ptr) (i5 : Zig.Slice) : Zig.MM unloadLocals unloadExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).top)
    let i12 ← pure (i11)
    let i13 ← pure (Zig.gt false i12 (0 : BitVec 64))
    if i13 then (do
      let i15 ← pure ((← get).top)
      let i16 ← Zig.sub false i15 (1 : BitVec 64)
      let _i17 ← modify (fun s => { s with top := i16 })
      let i18 ← pure ((← get).top)
      let i19 ← Zig.callM (Zig.ptrProject p2 (·.elem 4 i18))
      let i20 ← pure ((← get).top)
      let i21 ← pure i5.len
      let i22 ← pure (Zig.lt false i20 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site unloadLocals 26 .outOfBounds))) : Zig.MM unloadLocals unloadExit) with
      | .br23 => (do
        let i28 ← Zig.callM (Zig.checkIndex i5.len i20 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i20))
        let _i29 ← Zig.store (α := BitVec 32) 4 i19 i28
        pure .br10)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM unloadLocals unloadExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def unload (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i7 ← modify (fun s => { s with top := p1 })
    match ← ((do
      Zig.loop (unload.loop9 p2 i5) unload.again9) : Zig.MM unloadLocals unloadExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM unloadLocals unloadExit).run' (default : unloadLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] unload.loop9 unload

structure unwindLocals where
  top : BitVec 64
  i : BitVec 64
  sum : BitVec 32
  deriving Inhabited

inductive unwindExit where
  | ret (v : BitVec 32)
  | br25
  | br34
  | br15
  | br13
  | br67
  | br54
  | br52
  | rep14
  | rep53

def unwind.again53 : unwindExit → Bool
  | .rep53 => true
  | _ => false

def unwind.again14 : unwindExit → Bool
  | .rep14 => true
  | _ => false

def unwind.loop53 (i8 : Zig.Slice) : Zig.MM unwindLocals unwindExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i55 ← pure ((← get).top)
    let i56 ← pure (i55)
    let i57 ← pure (Zig.gt false i56 (0 : BitVec 64))
    if i57 then (do
      let i59 ← pure ((← get).top)
      let i60 ← Zig.sub false i59 (1 : BitVec 64)
      let _i61 ← modify (fun s => { s with top := i60 })
      let i62 ← pure ((← get).sum)
      let i63 ← pure (Zig.mulWrap i62 (31 : BitVec 32))
      let i64 ← pure ((← get).top)
      let i65 ← pure i8.len
      let i66 ← pure (Zig.lt false i64 i65)
      match ← ((do
        if i66 then (do
          pure .br67)
        else (do
          throw (.site unwindLocals 70 .outOfBounds))) : Zig.MM unwindLocals unwindExit) with
      | .br67 => (do
        let i72 ← Zig.callM (Zig.checkIndex i8.len i64 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i64))
        let i73 ← pure (Zig.addWrap i63 i72)
        let _i74 ← modify (fun s => { s with sum := i73 })
        pure .br54)
      | e => pure e)
    else (do
      pure .br52)) : Zig.MM unwindLocals unwindExit) with
  | .br54 => (do
    pure .rep53)
  | e => pure e

def unwind.loop14 (i5 : Zig.Slice) (i8 : Zig.Slice) : Zig.MM unwindLocals unwindExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i16 ← pure ((← get).i)
    let i17 ← pure i5.len
    let i18 ← pure (i16)
    let i19 ← pure (i17)
    let i20 ← pure (Zig.lt false i18 i19)
    if i20 then (do
      let i22 ← pure ((← get).top)
      let i23 ← pure i8.len
      let i24 ← pure (Zig.lt false i22 i23)
      match ← ((do
        if i24 then (do
          pure .br25)
        else (do
          throw (.site unwindLocals 28 .outOfBounds))) : Zig.MM unwindLocals unwindExit) with
      | .br25 => (do
        let i30 ← Zig.callM (Zig.checkIndex i8.len i22) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i22))
        let i31 ← pure ((← get).i)
        let i32 ← pure i5.len
        let i33 ← pure (Zig.lt false i31 i32)
        match ← ((do
          if i33 then (do
            pure .br34)
          else (do
            throw (.site unwindLocals 37 .outOfBounds))) : Zig.MM unwindLocals unwindExit) with
        | .br34 => (do
          let i39 ← Zig.callM (Zig.checkIndex i5.len i31 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i31))
          let _i40 ← Zig.store (α := BitVec 32) 4 i30 i39
          let i41 ← pure ((← get).top)
          let i42 ← Zig.add false i41 (1 : BitVec 64)
          let _i43 ← modify (fun s => { s with top := i42 })
          let i44 ← pure ((← get).i)
          let i45 ← Zig.add false i44 (1 : BitVec 64)
          let _i46 ← modify (fun s => { s with i := i45 })
          pure .br15)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br13)) : Zig.MM unwindLocals unwindExit) with
  | .br15 => (do
    pure .rep14)
  | e => pure e

def unwind (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let i6 ← pure p2
    let i7 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let _i10 ← modify (fun s => { s with top := (0 : BitVec 64) })
    let _i12 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (unwind.loop14 i5 i8) unwind.again14) : Zig.MM unwindLocals unwindExit) with
    | .br13 => (do
      let _i51 ← modify (fun s => { s with sum := (0 : BitVec 32) })
      match ← ((do
        Zig.loop (unwind.loop53 i8) unwind.again53) : Zig.MM unwindLocals unwindExit) with
      | .br52 => (do
        let i78 ← pure ((← get).sum)
        pure (.ret i78))
      | e => pure e)
    | e => pure e) : Zig.MM unwindLocals unwindExit).run' (default : unwindLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unwind.loop53 unwind.loop14 unwind

end Moves