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

structure rankedLocals where
  n : BitVec 64
  k : BitVec 64
  i : BitVec 64
  sum : BitVec 32
  i_air2lean1 : BitVec 64
  m : BitVec 64
  deriving Inhabited

inductive rankedExit where
  | ret (v : BitVec 32)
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
  | br142
  | br148
  | br159
  | br168
  | br196
  | br205
  | br192 (v : Bool)
  | br187
  | br227
  | br236
  | br223 (v : Bool)
  | br218
  | br177
  | br249
  | br261
  | br270
  | br279
  | br289
  | br179
  | br139
  | br134
  | br132
  | rep49
  | rep14
  | rep178
  | rep133

def ranked.again178 : rankedExit → Bool
  | .rep178 => true
  | _ => false

def ranked.again133 : rankedExit → Bool
  | .rep133 => true
  | _ => false

def ranked.again49 : rankedExit → Bool
  | .rep49 => true
  | _ => false

def ranked.again14 : rankedExit → Bool
  | .rep14 => true
  | _ => false

def ranked.loop178 (i8 : Zig.Slice) : Zig.MM rankedLocals rankedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i180 ← pure ((← get).i_air2lean1)
    let i181 ← Zig.mul false (2 : BitVec 64) i180
    let i182 ← Zig.add false i181 (1 : BitVec 64)
    let i183 ← Zig.add false i182 (1 : BitVec 64)
    let i185 ← pure ((← get).i_air2lean1)
    let _i186 ← modify (fun s => { s with m := i185 })
    match ← ((do
      let i188 ← pure ((← get).n)
      let i189 ← pure (i182)
      let i190 ← pure (i188)
      let i191 ← pure (Zig.lt false i189 i190)
      match ← ((do
        if i191 then (do
          let i194 ← pure i8.len
          let i195 ← pure (Zig.lt false i182 i194)
          match ← ((do
            if i195 then (do
              pure .br196)
            else (do
              throw (.site rankedLocals 199 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br196 => (do
            let i201 ← Zig.callM (Zig.checkIndex i8.len i182 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i182))
            let i202 ← pure ((← get).m)
            let i203 ← pure i8.len
            let i204 ← pure (Zig.lt false i202 i203)
            match ← ((do
              if i204 then (do
                pure .br205)
              else (do
                throw (.site rankedLocals 208 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br205 => (do
              let i210 ← Zig.callM (Zig.checkIndex i8.len i202 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i202))
              let i211 ← pure (Zig.gt false i201 i210)
              pure (.br192 i211))
            | e => pure e)
          | e => pure e)
        else (do
          pure (.br192 false))) : Zig.MM rankedLocals rankedExit) with
      | .br192 v192 => (do
        if v192 then (do
          let _i215 ← modify (fun s => { s with m := i182 })
          pure .br187)
        else (do
          pure .br187))
      | e => pure e) : Zig.MM rankedLocals rankedExit) with
    | .br187 => (do
      match ← ((do
        let i219 ← pure ((← get).n)
        let i220 ← pure (i183)
        let i221 ← pure (i219)
        let i222 ← pure (Zig.lt false i220 i221)
        match ← ((do
          if i222 then (do
            let i225 ← pure i8.len
            let i226 ← pure (Zig.lt false i183 i225)
            match ← ((do
              if i226 then (do
                pure .br227)
              else (do
                throw (.site rankedLocals 230 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br227 => (do
              let i232 ← Zig.callM (Zig.checkIndex i8.len i183 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i183))
              let i233 ← pure ((← get).m)
              let i234 ← pure i8.len
              let i235 ← pure (Zig.lt false i233 i234)
              match ← ((do
                if i235 then (do
                  pure .br236)
                else (do
                  throw (.site rankedLocals 239 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
              | .br236 => (do
                let i241 ← Zig.callM (Zig.checkIndex i8.len i233 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i233))
                let i242 ← pure (Zig.gt false i232 i241)
                pure (.br223 i242))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br223 false))) : Zig.MM rankedLocals rankedExit) with
        | .br223 v223 => (do
          if v223 then (do
            let _i246 ← modify (fun s => { s with m := i183 })
            pure .br218)
          else (do
            pure .br218))
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br218 => (do
        match ← ((do
          let i250 ← pure ((← get).m)
          let i251 ← pure ((← get).i_air2lean1)
          let i252 ← pure (i250)
          let i253 ← pure (i251)
          let i254 ← pure (i252 == i253)
          if i254 then (do
            pure .br177)
          else (do
            pure .br249)) : Zig.MM rankedLocals rankedExit) with
        | .br249 => (do
          let i258 ← pure ((← get).i_air2lean1)
          let i259 ← pure i8.len
          let i260 ← pure (Zig.lt false i258 i259)
          match ← ((do
            if i260 then (do
              pure .br261)
            else (do
              throw (.site rankedLocals 264 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br261 => (do
            let i266 ← Zig.callM (Zig.checkIndex i8.len i258 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i258))
            let i267 ← pure ((← get).i_air2lean1)
            let i268 ← pure i8.len
            let i269 ← pure (Zig.lt false i267 i268)
            match ← ((do
              if i269 then (do
                pure .br270)
              else (do
                throw (.site rankedLocals 273 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br270 => (do
              let i275 ← Zig.callM (Zig.checkIndex i8.len i267) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i267))
              let i276 ← pure ((← get).m)
              let i277 ← pure i8.len
              let i278 ← pure (Zig.lt false i276 i277)
              match ← ((do
                if i278 then (do
                  pure .br279)
                else (do
                  throw (.site rankedLocals 282 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
              | .br279 => (do
                let i284 ← Zig.callM (Zig.checkIndex i8.len i276 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i276))
                let _i285 ← Zig.store (α := BitVec 32) 4 i275 i284
                let i286 ← pure ((← get).m)
                let i287 ← pure i8.len
                let i288 ← pure (Zig.lt false i286 i287)
                match ← ((do
                  if i288 then (do
                    pure .br289)
                  else (do
                    throw (.site rankedLocals 292 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
                | .br289 => (do
                  let i294 ← Zig.callM (Zig.checkIndex i8.len i286) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i286))
                  let _i295 ← Zig.store (α := BitVec 32) 4 i294 i266
                  let i296 ← pure ((← get).m)
                  let _i297 ← modify (fun s => { s with i_air2lean1 := i296 })
                  pure .br179)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM rankedLocals rankedExit) with
  | .br179 => (do
    pure .rep178)
  | e => pure e

def ranked.loop133 (i8 : Zig.Slice) : Zig.MM rankedLocals rankedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i135 ← pure ((← get).n)
    let i136 ← pure (i135)
    let i137 ← pure (Zig.gt false i136 (0 : BitVec 64))
    if i137 then (do
      match ← ((do
        let i140 ← pure i8.len
        let i141 ← pure (Zig.lt false (0 : BitVec 64) i140)
        match ← ((do
          if i141 then (do
            pure .br142)
          else (do
            throw (.site rankedLocals 145 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
        | .br142 => (do
          let i147 ← Zig.callM (Zig.checkIndex i8.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 (0 : BitVec 64)))
          match ← ((do
            let i149 ← pure (i147 == (0 : BitVec 32))
            if i149 then (do
              let i151 ← pure ((← get).sum)
              pure (.ret i151))
            else (do
              pure .br148)) : Zig.MM rankedLocals rankedExit) with
          | .br148 => (do
            let i154 ← pure ((← get).n)
            let i155 ← Zig.sub false i154 (1 : BitVec 64)
            let _i156 ← modify (fun s => { s with n := i155 })
            let i157 ← pure i8.len
            let i158 ← pure (Zig.lt false (0 : BitVec 64) i157)
            match ← ((do
              if i158 then (do
                pure .br159)
              else (do
                throw (.site rankedLocals 162 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br159 => (do
              let i164 ← Zig.callM (Zig.checkIndex i8.len (0 : BitVec 64)) >>= fun _ => pure i8.ptr
              let i165 ← pure ((← get).n)
              let i166 ← pure i8.len
              let i167 ← pure (Zig.lt false i165 i166)
              match ← ((do
                if i167 then (do
                  pure .br168)
                else (do
                  throw (.site rankedLocals 171 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
              | .br168 => (do
                let i173 ← Zig.callM (Zig.checkIndex i8.len i165 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i165))
                let _i174 ← Zig.store (α := BitVec 32) 4 i164 i173
                let _i176 ← modify (fun s => { s with i_air2lean1 := (0 : BitVec 64) })
                match ← ((do
                  Zig.loop (ranked.loop178 i8) ranked.again178) : Zig.MM rankedLocals rankedExit) with
                | .br177 => (do
                  let i300 ← pure ((← get).sum)
                  let i301 ← pure (Zig.mulWrap i300 (31 : BitVec 32))
                  let i302 ← pure (Zig.addWrap i301 i147)
                  let _i303 ← modify (fun s => { s with sum := i302 })
                  pure .br139)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br139 => (do
        pure .br134)
      | e => pure e)
    else (do
      pure .br132)) : Zig.MM rankedLocals rankedExit) with
  | .br134 => (do
    pure .rep133)
  | e => pure e

def ranked.loop49 (i8 : Zig.Slice) : Zig.MM rankedLocals rankedExit := do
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
              throw (.site rankedLocals 66 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br63 => (do
            let i68 ← Zig.callM (Zig.checkIndex i8.len i60 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i60))
            let i69 ← pure i8.len
            let i70 ← pure (Zig.lt false i58 i69)
            match ← ((do
              if i70 then (do
                pure .br71)
              else (do
                throw (.site rankedLocals 74 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br71 => (do
              let i76 ← Zig.callM (Zig.checkIndex i8.len i58 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i58))
              let i77 ← pure (Zig.gt false i68 i76)
              let i78 ← pure (!i77)
              if i78 then (do
                pure .br48)
              else (do
                pure .br59))
            | e => pure e)
          | e => pure e) : Zig.MM rankedLocals rankedExit) with
        | .br59 => (do
          let i82 ← pure ((← get).i)
          let i83 ← pure i8.len
          let i84 ← pure (Zig.lt false i82 i83)
          match ← ((do
            if i84 then (do
              pure .br85)
            else (do
              throw (.site rankedLocals 88 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br85 => (do
            let i90 ← Zig.callM (Zig.checkIndex i8.len i82 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i82))
            let i91 ← pure ((← get).i)
            let i92 ← pure i8.len
            let i93 ← pure (Zig.lt false i91 i92)
            match ← ((do
              if i93 then (do
                pure .br94)
              else (do
                throw (.site rankedLocals 97 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
            | .br94 => (do
              let i99 ← Zig.callM (Zig.checkIndex i8.len i91) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i91))
              let i100 ← pure i8.len
              let i101 ← pure (Zig.lt false i58 i100)
              match ← ((do
                if i101 then (do
                  pure .br102)
                else (do
                  throw (.site rankedLocals 105 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
              | .br102 => (do
                let i107 ← Zig.callM (Zig.checkIndex i8.len i58 >>= fun _ => Zig.load (BitVec 32) 4 (i8.ptr.elem 4 i58))
                let _i108 ← Zig.store (α := BitVec 32) 4 i99 i107
                let i109 ← pure i8.len
                let i110 ← pure (Zig.lt false i58 i109)
                match ← ((do
                  if i110 then (do
                    pure .br111)
                  else (do
                    throw (.site rankedLocals 114 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
                | .br111 => (do
                  let i116 ← Zig.callM (Zig.checkIndex i8.len i58) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i58))
                  let _i117 ← Zig.store (α := BitVec 32) 4 i116 i90
                  let _i118 ← modify (fun s => { s with i := i58 })
                  pure .br55)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br55 => (do
        pure .br50)
      | e => pure e)
    else (do
      pure .br48)) : Zig.MM rankedLocals rankedExit) with
  | .br50 => (do
    pure .rep49)
  | e => pure e

def ranked.loop14 (i5 : Zig.Slice) (i8 : Zig.Slice) : Zig.MM rankedLocals rankedExit := do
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
            throw (.site rankedLocals 29 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
        | .br26 => (do
          let i31 ← Zig.callM (Zig.checkIndex i8.len i23) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i23))
          let i32 ← pure ((← get).k)
          let i33 ← pure i5.len
          let i34 ← pure (Zig.lt false i32 i33)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site rankedLocals 38 .outOfBounds))) : Zig.MM rankedLocals rankedExit) with
          | .br35 => (do
            let i40 ← Zig.callM (Zig.checkIndex i5.len i32 >>= fun _ => Zig.load (BitVec 32) 4 (i5.ptr.elem 4 i32))
            let _i41 ← Zig.store (α := BitVec 32) 4 i31 i40
            let i43 ← pure ((← get).n)
            let _i44 ← modify (fun s => { s with i := i43 })
            let i45 ← pure ((← get).n)
            let i46 ← Zig.add false i45 (1 : BitVec 64)
            let _i47 ← modify (fun s => { s with n := i46 })
            match ← ((do
              Zig.loop (ranked.loop49 i8) ranked.again49) : Zig.MM rankedLocals rankedExit) with
            | .br48 => (do
              pure .br22)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM rankedLocals rankedExit) with
      | .br22 => (do
        let i124 ← pure ((← get).k)
        let i125 ← Zig.add false i124 (1 : BitVec 64)
        let _i126 ← modify (fun s => { s with k := i125 })
        pure .br15)
      | e => pure e)
    else (do
      pure .br13)) : Zig.MM rankedLocals rankedExit) with
  | .br15 => (do
    pure .rep14)
  | e => pure e

def ranked (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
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
      Zig.loop (ranked.loop14 i5 i8) ranked.again14) : Zig.MM rankedLocals rankedExit) with
    | .br13 => (do
      let _i131 ← modify (fun s => { s with sum := (0 : BitVec 32) })
      match ← ((do
        Zig.loop (ranked.loop133 i8) ranked.again133) : Zig.MM rankedLocals rankedExit) with
      | .br132 => (do
        let i308 ← pure ((← get).sum)
        pure (.ret i308))
      | e => pure e)
    | e => pure e) : Zig.MM rankedLocals rankedExit).run' (default : rankedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] ranked.loop178 ranked.loop133 ranked.loop49 ranked.loop14 ranked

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