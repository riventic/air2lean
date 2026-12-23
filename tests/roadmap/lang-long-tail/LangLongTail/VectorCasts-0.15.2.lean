-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace VectorCasts

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure mem_eqlBytesLocals where
  x : BitVec 32
  local101 : BitVec 64
  local172 : BitVec 64
  deriving Inhabited

inductive mem_eqlBytesExit where
  | ret (v : Bool)
  | br2
  | br15 (v : Bool)
  | br11
  | br37
  | br45
  | br56
  | br66
  | br78
  | br88
  | br30
  | br130
  | br143
  | br118
  | br115
  | br25
  | br162
  | br164
  | br166
  | br168
  | br170
  | br193
  | br207
  | br215 (v : Bool)
  | br214
  | br181
  | br178
  | br235
  | br250
  | br257 (v : Bool)
  | rep116
  | rep179

def mem_eqlBytes.again179 : mem_eqlBytesExit → Bool
  | .rep179 => true
  | _ => false

def mem_eqlBytes.again116 : mem_eqlBytesExit → Bool
  | .rep116 => true
  | _ => false

def mem_eqlBytes.loop179 (p0 : Zig.Slice) (p1 : Zig.Slice) (i177 : BitVec 64) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit := do
  Zig.callM Zig.tick
  let i180 ← pure ((← get).local172)
  match ← ((do
    let i182 ← pure (i180)
    let i183 ← pure (i177)
    let i184 ← pure (Zig.lt false i182 i183)
    if i184 then (do
      let i186 ← Zig.mul false i180 (16 : BitVec 64)
      let i187 ← pure p0.ptr
      let i188 ← Zig.callM (Zig.ptrProject i187 (·.elem 1 i186))
      let i189 ← Zig.add false i186 (16 : BitVec 64) (safe := false)
      let i190 ← pure (i188)
      let i191 ← pure p0.len
      let i192 ← pure (Zig.le false i189 i191)
      match ← ((do
        if i192 then (do
          pure .br193)
        else (do
          throw (.site mem_eqlBytesLocals 196 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
      | .br193 => (do
        let i198 ← Zig.load (Vector (BitVec 8) 16) 1 i190
        let i199 ← pure (⟨i198⟩ : Zig.Vec (BitVec 8) 16)
        let i200 ← Zig.mul false i180 (16 : BitVec 64)
        let i201 ← pure p1.ptr
        let i202 ← Zig.callM (Zig.ptrProject i201 (·.elem 1 i200))
        let i203 ← Zig.add false i200 (16 : BitVec 64) (safe := false)
        let i204 ← pure (i202)
        let i205 ← pure p1.len
        let i206 ← pure (Zig.le false i203 i205)
        match ← ((do
          if i206 then (do
            pure .br207)
          else (do
            throw (.site mem_eqlBytesLocals 210 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
        | .br207 => (do
          let i212 ← Zig.load (Vector (BitVec 8) 16) 1 i204
          let i213 ← pure (⟨i212⟩ : Zig.Vec (BitVec 8) 16)
          match ← ((do
            match ← ((do
              let i216 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 != x1)) i199 i213
              let i217 ← pure (Zig.Vec.reduce (· || ·) i216)
              pure (.br215 i217)) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
            | .br215 v215 => (do
              if v215 then (do
                pure (.ret false))
              else (do
                pure .br214))
            | e => pure e) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
          | .br214 => (do
            pure .br181)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br178)) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
  | .br181 => (do
    let i224 ← Zig.add false i180 (1 : BitVec 64) (safe := false)
    let _i225 ← modify (fun s => { s with local172 := i224 })
    pure .rep179)
  | e => pure e

def mem_eqlBytes.loop116 (p0 : Zig.Slice) (p1 : Zig.Slice) (i114 : Vector (BitVec 64) 4) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit := do
  Zig.callM Zig.tick
  let i117 ← pure ((← get).local101)
  match ← ((do
    let i119 ← pure (i117)
    let i120 ← pure (Zig.lt false i119 (4 : BitVec 64))
    if i120 then (do
      let i122 ← Zig.callR (Zig.vindex i114 i117)
      let i123 ← pure ((← get).x)
      let i124 ← pure p0.ptr
      let i125 ← Zig.callM (Zig.ptrProject i124 (·.elem 1 i122))
      let i126 ← Zig.add false i122 (4 : BitVec 64) (safe := false)
      let i127 ← pure (i125)
      let i128 ← pure p0.len
      let i129 ← pure (Zig.le false i126 i128)
      match ← ((do
        if i129 then (do
          pure .br130)
        else (do
          throw (.site mem_eqlBytesLocals 133 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
      | .br130 => (do
        let i135 ← Zig.load (Vector (BitVec 8) 4) 1 i127
        let i136 ← Zig.reprCast (BitVec 32) (i135 : Vector (BitVec 8) 4)
        let i137 ← pure p1.ptr
        let i138 ← Zig.callM (Zig.ptrProject i137 (·.elem 1 i122))
        let i139 ← Zig.add false i122 (4 : BitVec 64) (safe := false)
        let i140 ← pure (i138)
        let i141 ← pure p1.len
        let i142 ← pure (Zig.le false i139 i141)
        match ← ((do
          if i142 then (do
            pure .br143)
          else (do
            throw (.site mem_eqlBytesLocals 146 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
        | .br143 => (do
          let i148 ← Zig.load (Vector (BitVec 8) 4) 1 i140
          let i149 ← Zig.reprCast (BitVec 32) (i148 : Vector (BitVec 8) 4)
          let i150 ← pure (i136 ^^^ i149)
          let i151 ← pure (i123 ||| i150)
          let _i152 ← modify (fun s => { s with x := i151 })
          pure .br118)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br115)) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
  | .br118 => (do
    let i155 ← Zig.add false i117 (1 : BitVec 64) (safe := false)
    let _i156 ← modify (fun s => { s with local101 := i155 })
    pure .rep116)
  | e => pure e

def mem_eqlBytes (p0 : Zig.Slice) (p1 : Zig.Slice) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0.len
      let i4 ← pure p1.len
      let i5 ← pure (i3)
      let i6 ← pure (i4)
      let i7 ← pure (i5 != i6)
      if i7 then (do
        pure (.ret false))
      else (do
        pure .br2)) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
    | .br2 => (do
      match ← ((do
        let i12 ← pure p0.len
        let i13 ← pure (i12)
        let i14 ← pure (i13 == (0 : BitVec 64))
        match ← ((do
          if i14 then (do
            pure (.br15 true))
          else (do
            let i18 ← pure p0.ptr
            let i19 ← pure p1.ptr
            let i20 ← Zig.callM (Zig.ptrEqAddr i18 i19)
            pure (.br15 i20))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
        | .br15 v15 => (do
          if v15 then (do
            pure (.ret true))
          else (do
            pure .br11))
        | e => pure e) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
      | .br11 => (do
        match ← ((do
          let i26 ← pure p0.len
          let i27 ← pure (i26)
          let i28 ← pure (Zig.le false i27 (16 : BitVec 64))
          if i28 then (do
            match ← ((do
              let i31 ← pure p0.len
              let i32 ← pure (i31)
              let i33 ← pure (Zig.lt false i32 (4 : BitVec 64))
              if i33 then (do
                let i35 ← pure p0.len
                let i36 ← pure (Zig.lt false (0 : BitVec 64) i35)
                match ← ((do
                  if i36 then (do
                    pure .br37)
                  else (do
                    throw (.site mem_eqlBytesLocals 40 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                | .br37 => (do
                  let i42 ← Zig.callM (Zig.checkIndex p0.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (p0.ptr.elem 1 (0 : BitVec 64)))
                  let i43 ← pure p1.len
                  let i44 ← pure (Zig.lt false (0 : BitVec 64) i43)
                  match ← ((do
                    if i44 then (do
                      pure .br45)
                    else (do
                      throw (.site mem_eqlBytesLocals 48 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                  | .br45 => (do
                    let i50 ← Zig.callM (Zig.checkIndex p1.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (p1.ptr.elem 1 (0 : BitVec 64)))
                    let i51 ← pure (i42 ^^^ i50)
                    let i52 ← pure p0.len
                    let i53 ← Zig.sub false i52 (1 : BitVec 64)
                    let i54 ← pure p0.len
                    let i55 ← pure (Zig.lt false i53 i54)
                    match ← ((do
                      if i55 then (do
                        pure .br56)
                      else (do
                        throw (.site mem_eqlBytesLocals 59 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                    | .br56 => (do
                      let i61 ← Zig.callM (Zig.checkIndex p0.len i53 >>= fun _ => Zig.load (BitVec 8) 1 (p0.ptr.elem 1 i53))
                      let i62 ← pure p0.len
                      let i63 ← Zig.sub false i62 (1 : BitVec 64)
                      let i64 ← pure p1.len
                      let i65 ← pure (Zig.lt false i63 i64)
                      match ← ((do
                        if i65 then (do
                          pure .br66)
                        else (do
                          throw (.site mem_eqlBytesLocals 69 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                      | .br66 => (do
                        let i71 ← Zig.callM (Zig.checkIndex p1.len i63 >>= fun _ => Zig.load (BitVec 8) 1 (p1.ptr.elem 1 i63))
                        let i72 ← pure (i61 ^^^ i71)
                        let i73 ← pure (i51 ||| i72)
                        let i74 ← pure p0.len
                        let i75 ← Zig.divTrunc false i74 (2 : BitVec 64)
                        let i76 ← pure p0.len
                        let i77 ← pure (Zig.lt false i75 i76)
                        match ← ((do
                          if i77 then (do
                            pure .br78)
                          else (do
                            throw (.site mem_eqlBytesLocals 81 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                        | .br78 => (do
                          let i83 ← Zig.callM (Zig.checkIndex p0.len i75 >>= fun _ => Zig.load (BitVec 8) 1 (p0.ptr.elem 1 i75))
                          let i84 ← pure p0.len
                          let i85 ← Zig.divTrunc false i84 (2 : BitVec 64)
                          let i86 ← pure p1.len
                          let i87 ← pure (Zig.lt false i85 i86)
                          match ← ((do
                            if i87 then (do
                              pure .br88)
                            else (do
                              throw (.site mem_eqlBytesLocals 91 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                          | .br88 => (do
                            let i93 ← Zig.callM (Zig.checkIndex p1.len i85 >>= fun _ => Zig.load (BitVec 8) 1 (p1.ptr.elem 1 i85))
                            let i94 ← pure (i83 ^^^ i93)
                            let i95 ← pure (i73 ||| i94)
                            let i96 ← pure (i95 == (0 : BitVec 8))
                            pure (.ret i96))
                          | e => pure e)
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br30)) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
            | .br30 => (do
              let _i100 ← modify (fun s => { s with x := (0 : BitVec 32) })
              let _i102 ← modify (fun s => { s with local101 := (0 : BitVec 64) })
              let i103 ← pure p0.len
              let i104 ← Zig.sub false i103 (4 : BitVec 64)
              let i105 ← pure p0.len
              let i106 ← Zig.divTrunc false i105 (8 : BitVec 64)
              let i107 ← Zig.mul false i106 (4 : BitVec 64)
              let i108 ← pure p0.len
              let i109 ← Zig.sub false i108 (4 : BitVec 64)
              let i110 ← pure p0.len
              let i111 ← Zig.divTrunc false i110 (8 : BitVec 64)
              let i112 ← Zig.mul false i111 (4 : BitVec 64)
              let i113 ← Zig.sub false i109 i112
              let i114 ← pure (#v[(0 : BitVec 64), i104, i107, i113] : Vector (BitVec 64) 4)
              match ← ((do
                Zig.loop (mem_eqlBytes.loop116 p0 p1 i114) mem_eqlBytes.again116) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
              | .br115 => (do
                let i158 ← pure ((← get).x)
                let i159 ← pure (i158 == (0 : BitVec 32))
                pure (.ret i159))
              | e => pure e)
            | e => pure e)
          else (do
            pure .br25)) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
        | .br25 => (do
          match ← ((do
            pure .br162) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
          | .br162 => (do
            match ← ((do
              pure .br164) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
            | .br164 => (do
              match ← ((do
                pure .br166) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
              | .br166 => (do
                match ← ((do
                  pure .br168) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                | .br168 => (do
                  match ← ((do
                    pure .br170) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                  | .br170 => (do
                    let _i173 ← modify (fun s => { s with local172 := (0 : BitVec 64) })
                    let i174 ← pure p0.len
                    let i175 ← Zig.sub false i174 (1 : BitVec 64)
                    let i176 ← Zig.divTrunc false i175 (16 : BitVec 64)
                    let i177 ← Zig.sub false i176 (0 : BitVec 64)
                    match ← ((do
                      Zig.loop (mem_eqlBytes.loop179 p0 p1 i177) mem_eqlBytes.again179) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                    | .br178 => (do
                      let i227 ← pure p0.len
                      let i228 ← Zig.sub false i227 (16 : BitVec 64)
                      let i229 ← pure p0.ptr
                      let i230 ← Zig.callM (Zig.ptrProject i229 (·.elem 1 i228))
                      let i231 ← Zig.add false i228 (16 : BitVec 64) (safe := false)
                      let i232 ← pure (i230)
                      let i233 ← pure p0.len
                      let i234 ← pure (Zig.le false i231 i233)
                      match ← ((do
                        if i234 then (do
                          pure .br235)
                        else (do
                          throw (.site mem_eqlBytesLocals 238 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                      | .br235 => (do
                        let i240 ← Zig.load (Vector (BitVec 8) 16) 1 i232
                        let i241 ← pure (⟨i240⟩ : Zig.Vec (BitVec 8) 16)
                        let i242 ← pure p0.len
                        let i243 ← Zig.sub false i242 (16 : BitVec 64)
                        let i244 ← pure p1.ptr
                        let i245 ← Zig.callM (Zig.ptrProject i244 (·.elem 1 i243))
                        let i246 ← Zig.add false i243 (16 : BitVec 64) (safe := false)
                        let i247 ← pure (i245)
                        let i248 ← pure p1.len
                        let i249 ← pure (Zig.le false i246 i248)
                        match ← ((do
                          if i249 then (do
                            pure .br250)
                          else (do
                            throw (.site mem_eqlBytesLocals 253 .outOfBounds))) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                        | .br250 => (do
                          let i255 ← Zig.load (Vector (BitVec 8) 16) 1 i247
                          let i256 ← pure (⟨i255⟩ : Zig.Vec (BitVec 8) 16)
                          match ← ((do
                            let i258 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 != x1)) i241 i256
                            let i259 ← pure (Zig.Vec.reduce (· || ·) i258)
                            pure (.br257 i259)) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit) with
                          | .br257 v257 => (do
                            let i261 ← pure (!v257)
                            pure (.ret i261))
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
    | e => pure e) : Zig.MM mem_eqlBytesLocals mem_eqlBytesExit).run' (default : mem_eqlBytesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_eqlBytes.loop179 mem_eqlBytes.loop116 mem_eqlBytes

structure mem_sliceAsBytes__anon_ea9612f03fedLocals where
  deriving Inhabited

inductive mem_sliceAsBytes__anon_ea9612f03fedExit where
  | ret (v : Zig.Slice)
  | br8
  | br7
  | br5 (v : Bool)
  | br1

def mem_sliceAsBytes__anon_ea9612f03fed (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0.len
      let i3 ← pure (i2)
      let i4 ← pure (i3 == (0 : BitVec 64))
      match ← ((do
        if i4 then (do
          match ← ((do
            match ← ((do
              pure .br8) : Zig.MM mem_sliceAsBytes__anon_ea9612f03fedLocals mem_sliceAsBytes__anon_ea9612f03fedExit) with
            | .br8 => (do
              pure .br7)
            | e => pure e) : Zig.MM mem_sliceAsBytes__anon_ea9612f03fedLocals mem_sliceAsBytes__anon_ea9612f03fedExit) with
          | .br7 => (do
            pure (.br5 true))
          | e => pure e)
        else (do
          pure (.br5 false))) : Zig.MM mem_sliceAsBytes__anon_ea9612f03fedLocals mem_sliceAsBytes__anon_ea9612f03fedExit) with
      | .br5 v5 => (do
        if v5 then (do
          pure (.ret (⟨(⟨some 0, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice)))
        else (do
          pure .br1))
      | e => pure e) : Zig.MM mem_sliceAsBytes__anon_ea9612f03fedLocals mem_sliceAsBytes__anon_ea9612f03fedExit) with
    | .br1 => (do
      let i16 ← pure p0.ptr
      let i17 ← pure p0.len
      let i18 ← Zig.mul false i17 (1 : BitVec 64)
      let i19 ← pure i16
      let i20 ← Zig.sub false i18 (0 : BitVec 64) (safe := false)
      let i21 ← Zig.callM (Zig.checkSliceEnd p0.len (0 : BitVec 64) i20 0 >>= fun _ => pure (⟨i19, i20⟩ : Zig.Slice))
      pure (.ret i21))
    | e => pure e) : Zig.MM mem_sliceAsBytes__anon_ea9612f03fedLocals mem_sliceAsBytes__anon_ea9612f03fedExit).run' (default : mem_sliceAsBytes__anon_ea9612f03fedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_sliceAsBytes__anon_ea9612f03fed

structure mem_eql__anon_f1fdef28237dLocals where
  deriving Inhabited

inductive mem_eql__anon_f1fdef28237dExit where
  | ret (v : Bool)
  | br3
  | br2

def mem_eql__anon_f1fdef28237d (p0 : Zig.Slice) (p1 : Zig.Slice) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      match ← ((do
        pure .br3) : Zig.MM mem_eql__anon_f1fdef28237dLocals mem_eql__anon_f1fdef28237dExit) with
      | .br3 => (do
        pure .br2)
      | e => pure e) : Zig.MM mem_eql__anon_f1fdef28237dLocals mem_eql__anon_f1fdef28237dExit) with
    | .br2 => (do
      let i6 ← Zig.callM (mem_sliceAsBytes__anon_ea9612f03fed p0)
      let i7 ← Zig.callM (mem_sliceAsBytes__anon_ea9612f03fed p1)
      let i8 ← Zig.callM (mem_eqlBytes i6 i7)
      pure (.ret i8))
    | e => pure e) : Zig.MM mem_eql__anon_f1fdef28237dLocals mem_eql__anon_f1fdef28237dExit).run' (default : mem_eql__anon_f1fdef28237dLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_eql__anon_f1fdef28237d

structure boolItemToLaneLocals where
  deriving Inhabited

inductive boolItemToLaneExit where
  | ret (v : Zig.Vec (Bool) 1)

def boolItemToLane (p0 : Vector (Bool) 1) : Zig.Result (Zig.Vec (Bool) 1) := do
  let e ← ((do
    let i1 ← pure (⟨p0⟩ : Zig.Vec (Bool) 1)
    pure (.ret i1)) : Zig.M boolItemToLaneLocals boolItemToLaneExit).run' (default : boolItemToLaneLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolItemToLane

structure boolLanesToByteLocals where
  deriving Inhabited

inductive boolLanesToByteExit where
  | ret (v : BitVec 8)

def boolLanesToByte (p0 : Zig.Vec (Bool) 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← Zig.reprCast (BitVec 8) (p0 : Zig.Vec (Bool) 8)
    pure (.ret i1)) : Zig.M boolLanesToByteLocals boolLanesToByteExit).run' (default : boolLanesToByteLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolLanesToByte

structure bytesToHalvesLocals where
  deriving Inhabited

inductive bytesToHalvesExit where
  | ret (v : Zig.Vec (BitVec 16) 2)

def bytesToHalves (p0 : Vector (BitVec 8) 4) : Zig.Result (Zig.Vec (BitVec 16) 2) := do
  let e ← ((do
    let i1 ← Zig.reprCast (Zig.Vec (BitVec 16) 2) (p0 : Vector (BitVec 8) 4)
    pure (.ret i1)) : Zig.M bytesToHalvesLocals bytesToHalvesExit).run' (default : bytesToHalvesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bytesToHalves

structure bytesToLanesLocals where
  deriving Inhabited

inductive bytesToLanesExit where
  | ret (v : Zig.Vec (BitVec 8) 4)

def bytesToLanes (p0 : Vector (BitVec 8) 4) : Zig.Result (Zig.Vec (BitVec 8) 4) := do
  let e ← ((do
    let i1 ← pure (⟨p0⟩ : Zig.Vec (BitVec 8) 4)
    pure (.ret i1)) : Zig.M bytesToLanesLocals bytesToLanesExit).run' (default : bytesToLanesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bytesToLanes

structure eqlChunkLocals where
  deriving Inhabited

inductive eqlChunkExit where
  | ret (v : Bool)

def eqlChunk (p0 : Vector (BitVec 8) 16) (p1 : Vector (BitVec 8) 16) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure (⟨p0⟩ : Zig.Vec (BitVec 8) 16)
    let i3 ← pure (⟨p1⟩ : Zig.Vec (BitVec 8) 16)
    let i4 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 != x1)) i2 i3
    let i5 ← pure (Zig.Vec.reduce (· || ·) i4)
    let i6 ← pure (!i5)
    pure (.ret i6)) : Zig.M eqlChunkLocals eqlChunkExit).run' (default : eqlChunkLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] eqlChunk

structure halvesToBytesLocals where
  deriving Inhabited

inductive halvesToBytesExit where
  | ret (v : Vector (BitVec 8) 4)

def halvesToBytes (p0 : Zig.Vec (BitVec 16) 2) : Zig.Result (Vector (BitVec 8) 4) := do
  let e ← ((do
    let i1 ← Zig.reprCast (Vector (BitVec 8) 4) (p0 : Zig.Vec (BitVec 16) 2)
    pure (.ret i1)) : Zig.M halvesToBytesLocals halvesToBytesExit).run' (default : halvesToBytesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] halvesToBytes

structure intToPackedLanesLocals where
  deriving Inhabited

inductive intToPackedLanesExit where
  | ret (v : Zig.Vec (BitVec 3) 3)

def intToPackedLanes (p0 : BitVec 9) : Zig.Result (Zig.Vec (BitVec 3) 3) := do
  let e ← ((do
    let i1 ← Zig.reprCast (Zig.Vec (BitVec 3) 3) (p0 : BitVec 9)
    pure (.ret i1)) : Zig.M intToPackedLanesLocals intToPackedLanesExit).run' (default : intToPackedLanesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToPackedLanes

structure lanesToBytesLocals where
  deriving Inhabited

inductive lanesToBytesExit where
  | ret (v : Vector (BitVec 8) 4)

def lanesToBytes (p0 : Zig.Vec (BitVec 8) 4) : Zig.Result (Vector (BitVec 8) 4) := do
  let e ← ((do
    let i1 ← pure (p0 : Zig.Vec (BitVec 8) 4).lanes
    pure (.ret i1)) : Zig.M lanesToBytesLocals lanesToBytesExit).run' (default : lanesToBytesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lanesToBytes

structure lanesToWordLocals where
  deriving Inhabited

inductive lanesToWordExit where
  | ret (v : BitVec 32)

def lanesToWord (p0 : Zig.Vec (BitVec 8) 4) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.reprCast (BitVec 32) (p0 : Zig.Vec (BitVec 8) 4)
    pure (.ret i1)) : Zig.M lanesToWordLocals lanesToWordExit).run' (default : lanesToWordLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lanesToWord

structure packedLanesToIntLocals where
  deriving Inhabited

inductive packedLanesToIntExit where
  | ret (v : BitVec 9)

def packedLanesToInt (p0 : Zig.Vec (BitVec 3) 3) : Zig.Result (BitVec 9) := do
  let e ← ((do
    let i1 ← Zig.reprCast (BitVec 9) (p0 : Zig.Vec (BitVec 3) 3)
    pure (.ret i1)) : Zig.M packedLanesToIntLocals packedLanesToIntExit).run' (default : packedLanesToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] packedLanesToInt

structure stdEqlLocals where
  deriving Inhabited

inductive stdEqlExit where
  | ret (v : Bool)

def stdEql (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← pure (⟨p0, (40 : BitVec 64)⟩ : Zig.Slice)
    let i3 ← pure (⟨p1, (40 : BitVec 64)⟩ : Zig.Slice)
    let i4 ← Zig.callM (mem_eql__anon_f1fdef28237d i2 i3)
    pure (.ret i4)) : Zig.MM stdEqlLocals stdEqlExit).run' (default : stdEqlLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] stdEql

structure u24ItemToLaneLocals where
  deriving Inhabited

inductive u24ItemToLaneExit where
  | ret (v : Zig.Vec (BitVec 24) 1)

def u24ItemToLane (p0 : Vector (BitVec 24) 1) : Zig.Result (Zig.Vec (BitVec 24) 1) := do
  let e ← ((do
    let i1 ← pure (⟨p0⟩ : Zig.Vec (BitVec 24) 1)
    pure (.ret i1)) : Zig.M u24ItemToLaneLocals u24ItemToLaneExit).run' (default : u24ItemToLaneLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] u24ItemToLane

structure u24LaneToItemLocals where
  deriving Inhabited

inductive u24LaneToItemExit where
  | ret (v : Vector (BitVec 24) 1)

def u24LaneToItem (p0 : Zig.Vec (BitVec 24) 1) : Zig.Result (Vector (BitVec 24) 1) := do
  let e ← ((do
    let i1 ← pure (p0 : Zig.Vec (BitVec 24) 1).lanes
    pure (.ret i1)) : Zig.M u24LaneToItemLocals u24LaneToItemExit).run' (default : u24LaneToItemLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] u24LaneToItem

structure wordToLanesLocals where
  deriving Inhabited

inductive wordToLanesExit where
  | ret (v : Zig.Vec (BitVec 8) 4)

def wordToLanes (p0 : BitVec 32) : Zig.Result (Zig.Vec (BitVec 8) 4) := do
  let e ← ((do
    let i1 ← Zig.reprCast (Zig.Vec (BitVec 8) 4) (p0 : BitVec 32)
    pure (.ret i1)) : Zig.M wordToLanesLocals wordToLanesExit).run' (default : wordToLanesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wordToLanes

end VectorCasts