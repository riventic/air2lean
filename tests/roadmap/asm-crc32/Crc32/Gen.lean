-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"generic","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["crc","enable_select_opt","ete","fp_armv8","fuse_adrp_add","fuse_aes","neon","trbe","use_postra_scheduler"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
import ZigLean


namespace Crc32

structure hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__ where
  crc : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__ :=
  Zig.Enc.record 4 4 (fun (v : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) => (v.crc)) (fun t => ({ crc := t } : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__ where
  crc : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__ :=
  Zig.Enc.record 4 4 (fun (v : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) => (v.crc)) (fun t => ({ crc := t } : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

def airIsa_4060038919_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 false .w64, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w64)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_4060038919_wf : airIsa_4060038919_block.check = none := by decide

def airIsa_4060038919 (i0 : BitVec 32) (i1 : BitVec 64) : BitVec 32 :=
  (airIsa_4060038919_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_4060038919_block airIsa_4060038919

def airIsa_653199540_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 false .w32, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w32)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_653199540_wf : airIsa_653199540_block.check = none := by decide

def airIsa_653199540 (i0 : BitVec 32) (i1 : BitVec 32) : BitVec 32 :=
  (airIsa_653199540_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_653199540_block airIsa_653199540

def airIsa_1168139059_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 false .w16, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w16)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_1168139059_wf : airIsa_1168139059_block.check = none := by decide

def airIsa_1168139059 (i0 : BitVec 32) (i1 : BitVec 16) : BitVec 32 :=
  (airIsa_1168139059_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_1168139059_block airIsa_1168139059

def airIsa_4079494032_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 false .w8, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w8)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_4079494032_wf : airIsa_4079494032_block.check = none := by decide

def airIsa_4079494032 (i0 : BitVec 32) (i1 : BitVec 8) : BitVec 32 :=
  (airIsa_4079494032_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_4079494032_block airIsa_4079494032

def airIsa_4075706400_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 true .w64, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w64)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_4075706400_wf : airIsa_4075706400_block.check = none := by decide

def airIsa_4075706400 (i0 : BitVec 32) (i1 : BitVec 64) : BitVec 32 :=
  (airIsa_4075706400_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_4075706400_block airIsa_4075706400

def airIsa_3761386951_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 true .w32, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w32)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_3761386951_wf : airIsa_3761386951_block.check = none := by decide

def airIsa_3761386951 (i0 : BitVec 32) (i1 : BitVec 32) : BitVec 32 :=
  (airIsa_3761386951_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_3761386951_block airIsa_3761386951

def airIsa_2095546920_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 true .w16, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w16)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_2095546920_wf : airIsa_2095546920_block.check = none := by decide

def airIsa_2095546920 (i0 : BitVec 32) (i1 : BitVec 16) : BitVec 32 :=
  (airIsa_2095546920_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_2095546920_block airIsa_2095546920

def airIsa_459914653_block : Zig.Isa.A64.Block where
  instrs := [{ op := .crc32 true .w8, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w32), (.vreg 2, .w8)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_459914653_wf : airIsa_459914653_block.check = none := by decide

def airIsa_459914653 (i0 : BitVec 32) (i1 : BitVec 8) : BitVec 32 :=
  (airIsa_459914653_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_459914653_block airIsa_459914653

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure crc32HardLocals where
  state : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive crc32HardExit where
  | ret (v : BitVec 32)
  | br25
  | br30 (v : BitVec 64)
  | br34 (v : BitVec 32)
  | br43
  | br51
  | br12
  | br10
  | br74
  | br79 (v : BitVec 32)
  | br83 (v : BitVec 32)
  | br92
  | br100
  | br61
  | br122
  | br127 (v : BitVec 16)
  | br131 (v : BitVec 32)
  | br140
  | br148
  | br109
  | br167
  | br173 (v : BitVec 32)
  | br157
  | br5 (v : BitVec 32)
  | rep11

def crc32Hard.again11 : crc32HardExit → Bool
  | .rep11 => true
  | _ => false

def crc32Hard.loop11  : Zig.MM crc32HardLocals crc32HardExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i14 ← pure (((← get).next).len)
    let i15 ← pure (i14)
    let i16 ← pure (Zig.ge false i15 (8 : BitVec 64))
    if i16 then (do
      let i18 ← pure ((← get).state)
      let i19 ← pure ((← get).next)
      let i20 ← pure i19.ptr
      let i21 ← pure i20
      let i22 ← pure (i21)
      let i23 ← pure i19.len
      let i24 ← pure (Zig.le false (8 : BitVec 64) i23)
      match ← ((do
        if i24 then (do
          pure .br25)
        else (do
          throw (.site crc32HardLocals 28 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
      | .br25 => (do
        match ← ((do
          let i31 ← Zig.load (Vector (BitVec 8) 8) 1 i22
          let i32 ← (pure (Zig.BitCast.ofLanes (i31)) : Zig.Result (BitVec 64))
          pure (.br30 i32)) : Zig.MM crc32HardLocals crc32HardExit) with
        | .br30 v30 => (do
          match ← ((do
            let i35 ← pure (airIsa_4060038919 i18 v30)
            pure (.br34 i35)) : Zig.MM crc32HardLocals crc32HardExit) with
          | .br34 v34 => (do
            let _i37 ← modify (fun s => { s with state := v34 })
            let i38 ← pure ((← get).next)
            let i39 ← pure i38.ptr
            let i40 ← Zig.callM (Zig.ptrProject i39 (·.elem 1 (8 : BitVec 64)))
            let i41 ← pure i38.len
            let i42 ← pure (Zig.le false (8 : BitVec 64) i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site crc32HardLocals 46 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
            | .br43 => (do
              let i48 ← Zig.sub false i41 (8 : BitVec 64) (safe := false)
              let i49 ← pure i38.len
              let i50 ← pure (Zig.le false i41 i49)
              match ← ((do
                if i50 then (do
                  pure .br51)
                else (do
                  throw (.site crc32HardLocals 54 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
              | .br51 => (do
                let i56 ← Zig.callM (Zig.checkSliceEnd i38.len (8 : BitVec 64) i48 0 >>= fun _ => pure (⟨i40, i48⟩ : Zig.Slice))
                let _i57 ← modify (fun s => { s with next := i56 })
                pure .br12)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM crc32HardLocals crc32HardExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def crc32Hard (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    match ← ((do
      let _i7 ← modify (fun s => { s with state := (4294967295 : BitVec 32) })
      let _i9 ← modify (fun s => { s with next := i4 })
      match ← ((do
        Zig.loop (crc32Hard.loop11 ) crc32Hard.again11) : Zig.MM crc32HardLocals crc32HardExit) with
      | .br10 => (do
        match ← ((do
          let i63 ← pure (((← get).next).len)
          let i64 ← pure (i63)
          let i65 ← pure (Zig.ge false i64 (4 : BitVec 64))
          if i65 then (do
            let i67 ← pure ((← get).state)
            let i68 ← pure ((← get).next)
            let i69 ← pure i68.ptr
            let i70 ← pure i69
            let i71 ← pure (i70)
            let i72 ← pure i68.len
            let i73 ← pure (Zig.le false (4 : BitVec 64) i72)
            match ← ((do
              if i73 then (do
                pure .br74)
              else (do
                throw (.site crc32HardLocals 77 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
            | .br74 => (do
              match ← ((do
                let i80 ← Zig.load (Vector (BitVec 8) 4) 1 i71
                let i81 ← (pure (Zig.BitCast.ofLanes (i80)) : Zig.Result (BitVec 32))
                pure (.br79 i81)) : Zig.MM crc32HardLocals crc32HardExit) with
              | .br79 v79 => (do
                match ← ((do
                  let i84 ← pure (airIsa_653199540 i67 v79)
                  pure (.br83 i84)) : Zig.MM crc32HardLocals crc32HardExit) with
                | .br83 v83 => (do
                  let _i86 ← modify (fun s => { s with state := v83 })
                  let i87 ← pure ((← get).next)
                  let i88 ← pure i87.ptr
                  let i89 ← Zig.callM (Zig.ptrProject i88 (·.elem 1 (4 : BitVec 64)))
                  let i90 ← pure i87.len
                  let i91 ← pure (Zig.le false (4 : BitVec 64) i90)
                  match ← ((do
                    if i91 then (do
                      pure .br92)
                    else (do
                      throw (.site crc32HardLocals 95 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
                  | .br92 => (do
                    let i97 ← Zig.sub false i90 (4 : BitVec 64) (safe := false)
                    let i98 ← pure i87.len
                    let i99 ← pure (Zig.le false i90 i98)
                    match ← ((do
                      if i99 then (do
                        pure .br100)
                      else (do
                        throw (.site crc32HardLocals 103 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
                    | .br100 => (do
                      let i105 ← Zig.callM (Zig.checkSliceEnd i87.len (4 : BitVec 64) i97 0 >>= fun _ => pure (⟨i89, i97⟩ : Zig.Slice))
                      let _i106 ← modify (fun s => { s with next := i105 })
                      pure .br61)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          else (do
            pure .br61)) : Zig.MM crc32HardLocals crc32HardExit) with
        | .br61 => (do
          match ← ((do
            let i111 ← pure (((← get).next).len)
            let i112 ← pure (i111)
            let i113 ← pure (Zig.ge false i112 (2 : BitVec 64))
            if i113 then (do
              let i115 ← pure ((← get).state)
              let i116 ← pure ((← get).next)
              let i117 ← pure i116.ptr
              let i118 ← pure i117
              let i119 ← pure (i118)
              let i120 ← pure i116.len
              let i121 ← pure (Zig.le false (2 : BitVec 64) i120)
              match ← ((do
                if i121 then (do
                  pure .br122)
                else (do
                  throw (.site crc32HardLocals 125 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
              | .br122 => (do
                match ← ((do
                  let i128 ← Zig.load (Vector (BitVec 8) 2) 1 i119
                  let i129 ← (pure (Zig.BitCast.ofLanes (i128)) : Zig.Result (BitVec 16))
                  pure (.br127 i129)) : Zig.MM crc32HardLocals crc32HardExit) with
                | .br127 v127 => (do
                  match ← ((do
                    let i132 ← pure (airIsa_1168139059 i115 v127)
                    pure (.br131 i132)) : Zig.MM crc32HardLocals crc32HardExit) with
                  | .br131 v131 => (do
                    let _i134 ← modify (fun s => { s with state := v131 })
                    let i135 ← pure ((← get).next)
                    let i136 ← pure i135.ptr
                    let i137 ← Zig.callM (Zig.ptrProject i136 (·.elem 1 (2 : BitVec 64)))
                    let i138 ← pure i135.len
                    let i139 ← pure (Zig.le false (2 : BitVec 64) i138)
                    match ← ((do
                      if i139 then (do
                        pure .br140)
                      else (do
                        throw (.site crc32HardLocals 143 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
                    | .br140 => (do
                      let i145 ← Zig.sub false i138 (2 : BitVec 64) (safe := false)
                      let i146 ← pure i135.len
                      let i147 ← pure (Zig.le false i138 i146)
                      match ← ((do
                        if i147 then (do
                          pure .br148)
                        else (do
                          throw (.site crc32HardLocals 151 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
                      | .br148 => (do
                        let i153 ← Zig.callM (Zig.checkSliceEnd i135.len (2 : BitVec 64) i145 0 >>= fun _ => pure (⟨i137, i145⟩ : Zig.Slice))
                        let _i154 ← modify (fun s => { s with next := i153 })
                        pure .br109)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            else (do
              pure .br109)) : Zig.MM crc32HardLocals crc32HardExit) with
          | .br109 => (do
            match ← ((do
              let i159 ← pure (((← get).next).len)
              let i160 ← pure (i159)
              let i161 ← pure (Zig.ge false i160 (1 : BitVec 64))
              if i161 then (do
                let i163 ← pure ((← get).state)
                let i164 ← pure ((← get).next)
                let i165 ← pure i164.len
                let i166 ← pure (Zig.lt false (0 : BitVec 64) i165)
                match ← ((do
                  if i166 then (do
                    pure .br167)
                  else (do
                    throw (.site crc32HardLocals 170 .outOfBounds))) : Zig.MM crc32HardLocals crc32HardExit) with
                | .br167 => (do
                  let i172 ← Zig.callM (Zig.checkIndex i164.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i164.ptr.elem 1 (0 : BitVec 64)))
                  match ← ((do
                    let i174 ← pure (airIsa_4079494032 i163 i172)
                    pure (.br173 i174)) : Zig.MM crc32HardLocals crc32HardExit) with
                  | .br173 v173 => (do
                    let _i176 ← modify (fun s => { s with state := v173 })
                    pure .br157)
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br157)) : Zig.MM crc32HardLocals crc32HardExit) with
            | .br157 => (do
              let i179 ← pure ((← get).state)
              let i180 ← pure (~~~i179)
              pure (.br5 i180))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e) : Zig.MM crc32HardLocals crc32HardExit) with
    | .br5 v5 => (do
      pure (.ret v5))
    | e => pure e) : Zig.MM crc32HardLocals crc32HardExit).run' (default : crc32HardLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] crc32Hard.loop11 crc32Hard

structure hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectLocals where
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectExit where
  | ret (v : BitVec 32)

def hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflect (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (Zig.bitReverse p0)
    pure (.ret i1)) : Zig.M hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectExit).run' (default : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflect

structure hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initLocals where
  local1 : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initExit where
  | ret (v : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__)

def hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___init  : Zig.Result (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) := do
  let e ← ((do
    let i0 ← Zig.call (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflect (4294967295 : BitVec 32))
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with crc := i0 } })
    pure (.ret (← get).local1)) : Zig.M hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initExit).run' (default : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___init

structure hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals where
  i : BitVec 64
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit where
  | ret
  | br19
  | br32
  | br28 (v : BitVec 32)
  | br13
  | br6
  | br4
  | rep5

def hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.again5 : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit → Bool
  | .rep5 => true
  | _ => false

def hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure p1.len
    let i9 ← pure (i7)
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      match ← ((do
        let i14 ← pure p0
        let i15 ← Zig.load (BitVec 32) 4 i14
        let i16 ← pure ((← get).i)
        let i17 ← pure p1.len
        let i18 ← pure (Zig.lt false i16 i17)
        match ← ((do
          if i18 then (do
            pure .br19)
          else (do
            throw (.site hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals 22 .outOfBounds))) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
        | .br19 => (do
          let i24 ← Zig.callM (Zig.checkIndex p1.len i16 >>= fun _ => Zig.load (BitVec 8) 1 (p1.ptr.elem 1 i16))
          let i25 ← Zig.intCast false false 32 i24 (safe := false)
          let i26 ← pure (i15 ^^^ i25)
          let i27 ← pure p0
          match ← ((do
            let i29 ← pure (Zig.trunc 8 i26)
            let i30 ← Zig.intCast false false 64 i29 (safe := false)
            let i31 ← pure (Zig.lt false i30 (256 : BitVec 64))
            match ← ((do
              if i31 then (do
                pure .br32)
              else (do
                throw (.site hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals 35 .outOfBounds))) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
            | .br32 => (do
              let i37 ← Zig.callR (Zig.vindex ((set_option maxRecDepth 2560 in #v[(0 : BitVec 32), (1996959894 : BitVec 32), (3993919788 : BitVec 32), (2567524794 : BitVec 32), (124634137 : BitVec 32), (1886057615 : BitVec 32), (3915621685 : BitVec 32), (2657392035 : BitVec 32), (249268274 : BitVec 32), (2044508324 : BitVec 32), (3772115230 : BitVec 32), (2547177864 : BitVec 32), (162941995 : BitVec 32), (2125561021 : BitVec 32), (3887607047 : BitVec 32), (2428444049 : BitVec 32), (498536548 : BitVec 32), (1789927666 : BitVec 32), (4089016648 : BitVec 32), (2227061214 : BitVec 32), (450548861 : BitVec 32), (1843258603 : BitVec 32), (4107580753 : BitVec 32), (2211677639 : BitVec 32), (325883990 : BitVec 32), (1684777152 : BitVec 32), (4251122042 : BitVec 32), (2321926636 : BitVec 32), (335633487 : BitVec 32), (1661365465 : BitVec 32), (4195302755 : BitVec 32), (2366115317 : BitVec 32), (997073096 : BitVec 32), (1281953886 : BitVec 32), (3579855332 : BitVec 32), (2724688242 : BitVec 32), (1006888145 : BitVec 32), (1258607687 : BitVec 32), (3524101629 : BitVec 32), (2768942443 : BitVec 32), (901097722 : BitVec 32), (1119000684 : BitVec 32), (3686517206 : BitVec 32), (2898065728 : BitVec 32), (853044451 : BitVec 32), (1172266101 : BitVec 32), (3705015759 : BitVec 32), (2882616665 : BitVec 32), (651767980 : BitVec 32), (1373503546 : BitVec 32), (3369554304 : BitVec 32), (3218104598 : BitVec 32), (565507253 : BitVec 32), (1454621731 : BitVec 32), (3485111705 : BitVec 32), (3099436303 : BitVec 32), (671266974 : BitVec 32), (1594198024 : BitVec 32), (3322730930 : BitVec 32), (2970347812 : BitVec 32), (795835527 : BitVec 32), (1483230225 : BitVec 32), (3244367275 : BitVec 32), (3060149565 : BitVec 32), (1994146192 : BitVec 32), (31158534 : BitVec 32), (2563907772 : BitVec 32), (4023717930 : BitVec 32), (1907459465 : BitVec 32), (112637215 : BitVec 32), (2680153253 : BitVec 32), (3904427059 : BitVec 32), (2013776290 : BitVec 32), (251722036 : BitVec 32), (2517215374 : BitVec 32), (3775830040 : BitVec 32), (2137656763 : BitVec 32), (141376813 : BitVec 32), (2439277719 : BitVec 32), (3865271297 : BitVec 32), (1802195444 : BitVec 32), (476864866 : BitVec 32), (2238001368 : BitVec 32), (4066508878 : BitVec 32), (1812370925 : BitVec 32), (453092731 : BitVec 32), (2181625025 : BitVec 32), (4111451223 : BitVec 32), (1706088902 : BitVec 32), (314042704 : BitVec 32), (2344532202 : BitVec 32), (4240017532 : BitVec 32), (1658658271 : BitVec 32), (366619977 : BitVec 32), (2362670323 : BitVec 32), (4224994405 : BitVec 32), (1303535960 : BitVec 32), (984961486 : BitVec 32), (2747007092 : BitVec 32), (3569037538 : BitVec 32), (1256170817 : BitVec 32), (1037604311 : BitVec 32), (2765210733 : BitVec 32), (3554079995 : BitVec 32), (1131014506 : BitVec 32), (879679996 : BitVec 32), (2909243462 : BitVec 32), (3663771856 : BitVec 32), (1141124467 : BitVec 32), (855842277 : BitVec 32), (2852801631 : BitVec 32), (3708648649 : BitVec 32), (1342533948 : BitVec 32), (654459306 : BitVec 32), (3188396048 : BitVec 32), (3373015174 : BitVec 32), (1466479909 : BitVec 32), (544179635 : BitVec 32), (3110523913 : BitVec 32), (3462522015 : BitVec 32), (1591671054 : BitVec 32), (702138776 : BitVec 32), (2966460450 : BitVec 32), (3352799412 : BitVec 32), (1504918807 : BitVec 32), (783551873 : BitVec 32), (3082640443 : BitVec 32), (3233442989 : BitVec 32), (3988292384 : BitVec 32), (2596254646 : BitVec 32), (62317068 : BitVec 32), (1957810842 : BitVec 32), (3939845945 : BitVec 32), (2647816111 : BitVec 32), (81470997 : BitVec 32), (1943803523 : BitVec 32), (3814918930 : BitVec 32), (2489596804 : BitVec 32), (225274430 : BitVec 32), (2053790376 : BitVec 32), (3826175755 : BitVec 32), (2466906013 : BitVec 32), (167816743 : BitVec 32), (2097651377 : BitVec 32), (4027552580 : BitVec 32), (2265490386 : BitVec 32), (503444072 : BitVec 32), (1762050814 : BitVec 32), (4150417245 : BitVec 32), (2154129355 : BitVec 32), (426522225 : BitVec 32), (1852507879 : BitVec 32), (4275313526 : BitVec 32), (2312317920 : BitVec 32), (282753626 : BitVec 32), (1742555852 : BitVec 32), (4189708143 : BitVec 32), (2394877945 : BitVec 32), (397917763 : BitVec 32), (1622183637 : BitVec 32), (3604390888 : BitVec 32), (2714866558 : BitVec 32), (953729732 : BitVec 32), (1340076626 : BitVec 32), (3518719985 : BitVec 32), (2797360999 : BitVec 32), (1068828381 : BitVec 32), (1219638859 : BitVec 32), (3624741850 : BitVec 32), (2936675148 : BitVec 32), (906185462 : BitVec 32), (1090812512 : BitVec 32), (3747672003 : BitVec 32), (2825379669 : BitVec 32), (829329135 : BitVec 32), (1181335161 : BitVec 32), (3412177804 : BitVec 32), (3160834842 : BitVec 32), (628085408 : BitVec 32), (1382605366 : BitVec 32), (3423369109 : BitVec 32), (3138078467 : BitVec 32), (570562233 : BitVec 32), (1426400815 : BitVec 32), (3317316542 : BitVec 32), (2998733608 : BitVec 32), (733239954 : BitVec 32), (1555261956 : BitVec 32), (3268935591 : BitVec 32), (3050360625 : BitVec 32), (752459403 : BitVec 32), (1541320221 : BitVec 32), (2607071920 : BitVec 32), (3965973030 : BitVec 32), (1969922972 : BitVec 32), (40735498 : BitVec 32), (2617837225 : BitVec 32), (3943577151 : BitVec 32), (1913087877 : BitVec 32), (83908371 : BitVec 32), (2512341634 : BitVec 32), (3803740692 : BitVec 32), (2075208622 : BitVec 32), (213261112 : BitVec 32), (2463272603 : BitVec 32), (3855990285 : BitVec 32), (2094854071 : BitVec 32), (198958881 : BitVec 32), (2262029012 : BitVec 32), (4057260610 : BitVec 32), (1759359992 : BitVec 32), (534414190 : BitVec 32), (2176718541 : BitVec 32), (4139329115 : BitVec 32), (1873836001 : BitVec 32), (414664567 : BitVec 32), (2282248934 : BitVec 32), (4279200368 : BitVec 32), (1711684554 : BitVec 32), (285281116 : BitVec 32), (2405801727 : BitVec 32), (4167216745 : BitVec 32), (1634467795 : BitVec 32), (376229701 : BitVec 32), (2685067896 : BitVec 32), (3608007406 : BitVec 32), (1308918612 : BitVec 32), (956543938 : BitVec 32), (2808555105 : BitVec 32), (3495958263 : BitVec 32), (1231636301 : BitVec 32), (1047427035 : BitVec 32), (2932959818 : BitVec 32), (3654703836 : BitVec 32), (1088359270 : BitVec 32), (936918000 : BitVec 32), (2847714899 : BitVec 32), (3736837829 : BitVec 32), (1202900863 : BitVec 32), (817233897 : BitVec 32), (3183342108 : BitVec 32), (3401237130 : BitVec 32), (1404277552 : BitVec 32), (615818150 : BitVec 32), (3134207493 : BitVec 32), (3453421203 : BitVec 32), (1423857449 : BitVec 32), (601450431 : BitVec 32), (3009837614 : BitVec 32), (3294710456 : BitVec 32), (1567103746 : BitVec 32), (711928724 : BitVec 32), (3020668471 : BitVec 32), (3272380065 : BitVec 32), (1510334235 : BitVec 32), (755167117 : BitVec 32)]) : Vector (BitVec 32) 256) i30)
              pure (.br28 i37))
            | e => pure e) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
          | .br28 v28 => (do
            let i39 ← pure p0
            let i40 ← Zig.load (BitVec 32) 4 i39
            let i41 ← pure (Zig.shr false i40 (8 : BitVec 5))
            let i42 ← pure (v28 ^^^ i41)
            let _i43 ← Zig.store (α := BitVec 32) 4 i27 i42
            pure .br13)
          | e => pure e)
        | e => pure e) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
      | .br13 => (do
        let i45 ← pure ((← get).i)
        let i46 ← Zig.add false i45 (1 : BitVec 64)
        let _i47 ← modify (fun s => { s with i := i46 })
        pure .br6)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5 p0 p1) hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.again5) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit).run' (default : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5 hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update

structure hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalLocals where
  c : BitVec 32
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalExit where
  | ret (v : BitVec 32)

def hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___final (p0 : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← pure ((p0).crc)
    let _i3 ← modify (fun s => { s with c := i2 })
    let i4 ← pure ((← get).c)
    let i5 ← pure (i4 ^^^ (4294967295 : BitVec 32))
    let i6 ← Zig.intCast false false 32 i5
    pure (.ret i6)) : Zig.M hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalExit).run' (default : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___final

structure hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashExit where
  | ret (v : BitVec 32)

def hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hash (p0 : Zig.Slice) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).c
    let i2 ← Zig.callR (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___init )
    let _i3 ← Zig.store (α := hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) 4 i1 i2
    let _i4 ← Zig.callM (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update i1 p0)
    let i5 ← Zig.load (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) 4 i1
    let i6 ← Zig.callR (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___final i5)
    pure (.ret i6)) : Zig.MM hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashLocals hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashExit).run' { (default : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hash

structure crc32SoftLocals where
  deriving Inhabited

inductive crc32SoftExit where
  | ret (v : BitVec 32)

def crc32Soft (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let i5 ← Zig.callM (hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hash i4)
    pure (.ret i5)) : Zig.MM crc32SoftLocals crc32SoftExit).run' (default : crc32SoftLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] crc32Soft

structure crc32cHardLocals where
  state : BitVec 32
  next : Zig.Slice
  deriving Inhabited

inductive crc32cHardExit where
  | ret (v : BitVec 32)
  | br25
  | br30 (v : BitVec 64)
  | br34 (v : BitVec 32)
  | br43
  | br51
  | br12
  | br10
  | br74
  | br79 (v : BitVec 32)
  | br83 (v : BitVec 32)
  | br92
  | br100
  | br61
  | br122
  | br127 (v : BitVec 16)
  | br131 (v : BitVec 32)
  | br140
  | br148
  | br109
  | br167
  | br173 (v : BitVec 32)
  | br157
  | br5 (v : BitVec 32)
  | rep11

def crc32cHard.again11 : crc32cHardExit → Bool
  | .rep11 => true
  | _ => false

def crc32cHard.loop11  : Zig.MM crc32cHardLocals crc32cHardExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i14 ← pure (((← get).next).len)
    let i15 ← pure (i14)
    let i16 ← pure (Zig.ge false i15 (8 : BitVec 64))
    if i16 then (do
      let i18 ← pure ((← get).state)
      let i19 ← pure ((← get).next)
      let i20 ← pure i19.ptr
      let i21 ← pure i20
      let i22 ← pure (i21)
      let i23 ← pure i19.len
      let i24 ← pure (Zig.le false (8 : BitVec 64) i23)
      match ← ((do
        if i24 then (do
          pure .br25)
        else (do
          throw (.site crc32cHardLocals 28 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
      | .br25 => (do
        match ← ((do
          let i31 ← Zig.load (Vector (BitVec 8) 8) 1 i22
          let i32 ← (pure (Zig.BitCast.ofLanes (i31)) : Zig.Result (BitVec 64))
          pure (.br30 i32)) : Zig.MM crc32cHardLocals crc32cHardExit) with
        | .br30 v30 => (do
          match ← ((do
            let i35 ← pure (airIsa_4075706400 i18 v30)
            pure (.br34 i35)) : Zig.MM crc32cHardLocals crc32cHardExit) with
          | .br34 v34 => (do
            let _i37 ← modify (fun s => { s with state := v34 })
            let i38 ← pure ((← get).next)
            let i39 ← pure i38.ptr
            let i40 ← Zig.callM (Zig.ptrProject i39 (·.elem 1 (8 : BitVec 64)))
            let i41 ← pure i38.len
            let i42 ← pure (Zig.le false (8 : BitVec 64) i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site crc32cHardLocals 46 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
            | .br43 => (do
              let i48 ← Zig.sub false i41 (8 : BitVec 64) (safe := false)
              let i49 ← pure i38.len
              let i50 ← pure (Zig.le false i41 i49)
              match ← ((do
                if i50 then (do
                  pure .br51)
                else (do
                  throw (.site crc32cHardLocals 54 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
              | .br51 => (do
                let i56 ← Zig.callM (Zig.checkSliceEnd i38.len (8 : BitVec 64) i48 0 >>= fun _ => pure (⟨i40, i48⟩ : Zig.Slice))
                let _i57 ← modify (fun s => { s with next := i56 })
                pure .br12)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM crc32cHardLocals crc32cHardExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def crc32cHard (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    match ← ((do
      let _i7 ← modify (fun s => { s with state := (4294967295 : BitVec 32) })
      let _i9 ← modify (fun s => { s with next := i4 })
      match ← ((do
        Zig.loop (crc32cHard.loop11 ) crc32cHard.again11) : Zig.MM crc32cHardLocals crc32cHardExit) with
      | .br10 => (do
        match ← ((do
          let i63 ← pure (((← get).next).len)
          let i64 ← pure (i63)
          let i65 ← pure (Zig.ge false i64 (4 : BitVec 64))
          if i65 then (do
            let i67 ← pure ((← get).state)
            let i68 ← pure ((← get).next)
            let i69 ← pure i68.ptr
            let i70 ← pure i69
            let i71 ← pure (i70)
            let i72 ← pure i68.len
            let i73 ← pure (Zig.le false (4 : BitVec 64) i72)
            match ← ((do
              if i73 then (do
                pure .br74)
              else (do
                throw (.site crc32cHardLocals 77 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
            | .br74 => (do
              match ← ((do
                let i80 ← Zig.load (Vector (BitVec 8) 4) 1 i71
                let i81 ← (pure (Zig.BitCast.ofLanes (i80)) : Zig.Result (BitVec 32))
                pure (.br79 i81)) : Zig.MM crc32cHardLocals crc32cHardExit) with
              | .br79 v79 => (do
                match ← ((do
                  let i84 ← pure (airIsa_3761386951 i67 v79)
                  pure (.br83 i84)) : Zig.MM crc32cHardLocals crc32cHardExit) with
                | .br83 v83 => (do
                  let _i86 ← modify (fun s => { s with state := v83 })
                  let i87 ← pure ((← get).next)
                  let i88 ← pure i87.ptr
                  let i89 ← Zig.callM (Zig.ptrProject i88 (·.elem 1 (4 : BitVec 64)))
                  let i90 ← pure i87.len
                  let i91 ← pure (Zig.le false (4 : BitVec 64) i90)
                  match ← ((do
                    if i91 then (do
                      pure .br92)
                    else (do
                      throw (.site crc32cHardLocals 95 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
                  | .br92 => (do
                    let i97 ← Zig.sub false i90 (4 : BitVec 64) (safe := false)
                    let i98 ← pure i87.len
                    let i99 ← pure (Zig.le false i90 i98)
                    match ← ((do
                      if i99 then (do
                        pure .br100)
                      else (do
                        throw (.site crc32cHardLocals 103 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
                    | .br100 => (do
                      let i105 ← Zig.callM (Zig.checkSliceEnd i87.len (4 : BitVec 64) i97 0 >>= fun _ => pure (⟨i89, i97⟩ : Zig.Slice))
                      let _i106 ← modify (fun s => { s with next := i105 })
                      pure .br61)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          else (do
            pure .br61)) : Zig.MM crc32cHardLocals crc32cHardExit) with
        | .br61 => (do
          match ← ((do
            let i111 ← pure (((← get).next).len)
            let i112 ← pure (i111)
            let i113 ← pure (Zig.ge false i112 (2 : BitVec 64))
            if i113 then (do
              let i115 ← pure ((← get).state)
              let i116 ← pure ((← get).next)
              let i117 ← pure i116.ptr
              let i118 ← pure i117
              let i119 ← pure (i118)
              let i120 ← pure i116.len
              let i121 ← pure (Zig.le false (2 : BitVec 64) i120)
              match ← ((do
                if i121 then (do
                  pure .br122)
                else (do
                  throw (.site crc32cHardLocals 125 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
              | .br122 => (do
                match ← ((do
                  let i128 ← Zig.load (Vector (BitVec 8) 2) 1 i119
                  let i129 ← (pure (Zig.BitCast.ofLanes (i128)) : Zig.Result (BitVec 16))
                  pure (.br127 i129)) : Zig.MM crc32cHardLocals crc32cHardExit) with
                | .br127 v127 => (do
                  match ← ((do
                    let i132 ← pure (airIsa_2095546920 i115 v127)
                    pure (.br131 i132)) : Zig.MM crc32cHardLocals crc32cHardExit) with
                  | .br131 v131 => (do
                    let _i134 ← modify (fun s => { s with state := v131 })
                    let i135 ← pure ((← get).next)
                    let i136 ← pure i135.ptr
                    let i137 ← Zig.callM (Zig.ptrProject i136 (·.elem 1 (2 : BitVec 64)))
                    let i138 ← pure i135.len
                    let i139 ← pure (Zig.le false (2 : BitVec 64) i138)
                    match ← ((do
                      if i139 then (do
                        pure .br140)
                      else (do
                        throw (.site crc32cHardLocals 143 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
                    | .br140 => (do
                      let i145 ← Zig.sub false i138 (2 : BitVec 64) (safe := false)
                      let i146 ← pure i135.len
                      let i147 ← pure (Zig.le false i138 i146)
                      match ← ((do
                        if i147 then (do
                          pure .br148)
                        else (do
                          throw (.site crc32cHardLocals 151 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
                      | .br148 => (do
                        let i153 ← Zig.callM (Zig.checkSliceEnd i135.len (2 : BitVec 64) i145 0 >>= fun _ => pure (⟨i137, i145⟩ : Zig.Slice))
                        let _i154 ← modify (fun s => { s with next := i153 })
                        pure .br109)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            else (do
              pure .br109)) : Zig.MM crc32cHardLocals crc32cHardExit) with
          | .br109 => (do
            match ← ((do
              let i159 ← pure (((← get).next).len)
              let i160 ← pure (i159)
              let i161 ← pure (Zig.ge false i160 (1 : BitVec 64))
              if i161 then (do
                let i163 ← pure ((← get).state)
                let i164 ← pure ((← get).next)
                let i165 ← pure i164.len
                let i166 ← pure (Zig.lt false (0 : BitVec 64) i165)
                match ← ((do
                  if i166 then (do
                    pure .br167)
                  else (do
                    throw (.site crc32cHardLocals 170 .outOfBounds))) : Zig.MM crc32cHardLocals crc32cHardExit) with
                | .br167 => (do
                  let i172 ← Zig.callM (Zig.checkIndex i164.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i164.ptr.elem 1 (0 : BitVec 64)))
                  match ← ((do
                    let i174 ← pure (airIsa_459914653 i163 i172)
                    pure (.br173 i174)) : Zig.MM crc32cHardLocals crc32cHardExit) with
                  | .br173 v173 => (do
                    let _i176 ← modify (fun s => { s with state := v173 })
                    pure .br157)
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br157)) : Zig.MM crc32cHardLocals crc32cHardExit) with
            | .br157 => (do
              let i179 ← pure ((← get).state)
              let i180 ← pure (~~~i179)
              pure (.br5 i180))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e) : Zig.MM crc32cHardLocals crc32cHardExit) with
    | .br5 v5 => (do
      pure (.ret v5))
    | e => pure e) : Zig.MM crc32cHardLocals crc32cHardExit).run' (default : crc32cHardLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] crc32cHard.loop11 crc32cHard

structure hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectLocals where
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectExit where
  | ret (v : BitVec 32)

def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflect (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (Zig.bitReverse p0)
    pure (.ret i1)) : Zig.M hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectExit).run' (default : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflectLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflect

structure hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initLocals where
  local1 : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initExit where
  | ret (v : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__)

def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___init  : Zig.Result (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) := do
  let e ← ((do
    let i0 ← Zig.call (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___reflect (4294967295 : BitVec 32))
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with crc := i0 } })
    pure (.ret (← get).local1)) : Zig.M hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initExit).run' (default : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___init

structure hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals where
  i : BitVec 64
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit where
  | ret
  | br19
  | br32
  | br28 (v : BitVec 32)
  | br13
  | br6
  | br4
  | rep5

def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.again5 : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit → Bool
  | .rep5 => true
  | _ => false

def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure p1.len
    let i9 ← pure (i7)
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      match ← ((do
        let i14 ← pure p0
        let i15 ← Zig.load (BitVec 32) 4 i14
        let i16 ← pure ((← get).i)
        let i17 ← pure p1.len
        let i18 ← pure (Zig.lt false i16 i17)
        match ← ((do
          if i18 then (do
            pure .br19)
          else (do
            throw (.site hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals 22 .outOfBounds))) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
        | .br19 => (do
          let i24 ← Zig.callM (Zig.checkIndex p1.len i16 >>= fun _ => Zig.load (BitVec 8) 1 (p1.ptr.elem 1 i16))
          let i25 ← Zig.intCast false false 32 i24 (safe := false)
          let i26 ← pure (i15 ^^^ i25)
          let i27 ← pure p0
          match ← ((do
            let i29 ← pure (Zig.trunc 8 i26)
            let i30 ← Zig.intCast false false 64 i29 (safe := false)
            let i31 ← pure (Zig.lt false i30 (256 : BitVec 64))
            match ← ((do
              if i31 then (do
                pure .br32)
              else (do
                throw (.site hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals 35 .outOfBounds))) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
            | .br32 => (do
              let i37 ← Zig.callR (Zig.vindex ((set_option maxRecDepth 2560 in #v[(0 : BitVec 32), (4067132163 : BitVec 32), (3778769143 : BitVec 32), (324072436 : BitVec 32), (3348797215 : BitVec 32), (904991772 : BitVec 32), (648144872 : BitVec 32), (3570033899 : BitVec 32), (2329499855 : BitVec 32), (2024987596 : BitVec 32), (1809983544 : BitVec 32), (2575936315 : BitVec 32), (1296289744 : BitVec 32), (3207089363 : BitVec 32), (2893594407 : BitVec 32), (1578318884 : BitVec 32), (274646895 : BitVec 32), (3795141740 : BitVec 32), (4049975192 : BitVec 32), (51262619 : BitVec 32), (3619967088 : BitVec 32), (632279923 : BitVec 32), (922689671 : BitVec 32), (3298075524 : BitVec 32), (2592579488 : BitVec 32), (1760304291 : BitVec 32), (2075979607 : BitVec 32), (2312596564 : BitVec 32), (1562183871 : BitVec 32), (2943781820 : BitVec 32), (3156637768 : BitVec 32), (1313733451 : BitVec 32), (549293790 : BitVec 32), (3537243613 : BitVec 32), (3246849577 : BitVec 32), (871202090 : BitVec 32), (3878099393 : BitVec 32), (357341890 : BitVec 32), (102525238 : BitVec 32), (4101499445 : BitVec 32), (2858735121 : BitVec 32), (1477399826 : BitVec 32), (1264559846 : BitVec 32), (3107202533 : BitVec 32), (1845379342 : BitVec 32), (2677391885 : BitVec 32), (2361733625 : BitVec 32), (2125378298 : BitVec 32), (820201905 : BitVec 32), (3263744690 : BitVec 32), (3520608582 : BitVec 32), (598981189 : BitVec 32), (4151959214 : BitVec 32), (85089709 : BitVec 32), (373468761 : BitVec 32), (3827903834 : BitVec 32), (3124367742 : BitVec 32), (1213305469 : BitVec 32), (1526817161 : BitVec 32), (2842354314 : BitVec 32), (2107672161 : BitVec 32), (2412447074 : BitVec 32), (2627466902 : BitVec 32), (1861252501 : BitVec 32), (1098587580 : BitVec 32), (3004210879 : BitVec 32), (2688576843 : BitVec 32), (1378610760 : BitVec 32), (2262928035 : BitVec 32), (1955203488 : BitVec 32), (1742404180 : BitVec 32), (2511436119 : BitVec 32), (3416409459 : BitVec 32), (969524848 : BitVec 32), (714683780 : BitVec 32), (3639785095 : BitVec 32), (205050476 : BitVec 32), (4266873199 : BitVec 32), (3976438427 : BitVec 32), (526918040 : BitVec 32), (1361435347 : BitVec 32), (2739821008 : BitVec 32), (2954799652 : BitVec 32), (1114974503 : BitVec 32), (2529119692 : BitVec 32), (1691668175 : BitVec 32), (2005155131 : BitVec 32), (2247081528 : BitVec 32), (3690758684 : BitVec 32), (697762079 : BitVec 32), (986182379 : BitVec 32), (3366744552 : BitVec 32), (476452099 : BitVec 32), (3993867776 : BitVec 32), (4250756596 : BitVec 32), (255256311 : BitVec 32), (1640403810 : BitVec 32), (2477592673 : BitVec 32), (2164122517 : BitVec 32), (1922457750 : BitVec 32), (2791048317 : BitVec 32), (1412925310 : BitVec 32), (1197962378 : BitVec 32), (3037525897 : BitVec 32), (3944729517 : BitVec 32), (427051182 : BitVec 32), (170179418 : BitVec 32), (4165941337 : BitVec 32), (746937522 : BitVec 32), (3740196785 : BitVec 32), (3451792453 : BitVec 32), (1070968646 : BitVec 32), (1905808397 : BitVec 32), (2213795598 : BitVec 32), (2426610938 : BitVec 32), (1657317369 : BitVec 32), (3053634322 : BitVec 32), (1147748369 : BitVec 32), (1463399397 : BitVec 32), (2773627110 : BitVec 32), (4215344322 : BitVec 32), (153784257 : BitVec 32), (444234805 : BitVec 32), (3893493558 : BitVec 32), (1021025245 : BitVec 32), (3467647198 : BitVec 32), (3722505002 : BitVec 32), (797665321 : BitVec 32), (2197175160 : BitVec 32), (1889384571 : BitVec 32), (1674398607 : BitVec 32), (2443626636 : BitVec 32), (1164749927 : BitVec 32), (3070701412 : BitVec 32), (2757221520 : BitVec 32), (1446797203 : BitVec 32), (137323447 : BitVec 32), (4198817972 : BitVec 32), (3910406976 : BitVec 32), (461344835 : BitVec 32), (3484808360 : BitVec 32), (1037989803 : BitVec 32), (781091935 : BitVec 32), (3705997148 : BitVec 32), (2460548119 : BitVec 32), (1623424788 : BitVec 32), (1939049696 : BitVec 32), (2180517859 : BitVec 32), (1429367560 : BitVec 32), (2807687179 : BitVec 32), (3020495871 : BitVec 32), (1180866812 : BitVec 32), (410100952 : BitVec 32), (3927582683 : BitVec 32), (4182430767 : BitVec 32), (186734380 : BitVec 32), (3756733383 : BitVec 32), (763408580 : BitVec 32), (1053836080 : BitVec 32), (3434856499 : BitVec 32), (2722870694 : BitVec 32), (1344288421 : BitVec 32), (1131464017 : BitVec 32), (2971354706 : BitVec 32), (1708204729 : BitVec 32), (2545590714 : BitVec 32), (2229949006 : BitVec 32), (1988219213 : BitVec 32), (680717673 : BitVec 32), (3673779818 : BitVec 32), (3383336350 : BitVec 32), (1002577565 : BitVec 32), (4010310262 : BitVec 32), (493091189 : BitVec 32), (238226049 : BitVec 32), (4233660802 : BitVec 32), (2987750089 : BitVec 32), (1082061258 : BitVec 32), (1395524158 : BitVec 32), (2705686845 : BitVec 32), (1972364758 : BitVec 32), (2279892693 : BitVec 32), (2494862625 : BitVec 32), (1725896226 : BitVec 32), (952904198 : BitVec 32), (3399985413 : BitVec 32), (3656866545 : BitVec 32), (731699698 : BitVec 32), (4283874585 : BitVec 32), (222117402 : BitVec 32), (510512622 : BitVec 32), (3959836397 : BitVec 32), (3280807620 : BitVec 32), (837199303 : BitVec 32), (582374963 : BitVec 32), (3504198960 : BitVec 32), (68661723 : BitVec 32), (4135334616 : BitVec 32), (3844915500 : BitVec 32), (390545967 : BitVec 32), (1230274059 : BitVec 32), (3141532936 : BitVec 32), (2825850620 : BitVec 32), (1510247935 : BitVec 32), (2395924756 : BitVec 32), (2091215383 : BitVec 32), (1878366691 : BitVec 32), (2644384480 : BitVec 32), (3553878443 : BitVec 32), (565732008 : BitVec 32), (854102364 : BitVec 32), (3229815391 : BitVec 32), (340358836 : BitVec 32), (3861050807 : BitVec 32), (4117890627 : BitVec 32), (119113024 : BitVec 32), (1493875044 : BitVec 32), (2875275879 : BitVec 32), (3090270611 : BitVec 32), (1247431312 : BitVec 32), (2660249211 : BitVec 32), (1828433272 : BitVec 32), (2141937292 : BitVec 32), (2378227087 : BitVec 32), (3811616794 : BitVec 32), (291187481 : BitVec 32), (34330861 : BitVec 32), (4032846830 : BitVec 32), (615137029 : BitVec 32), (3603020806 : BitVec 32), (3314634738 : BitVec 32), (939183345 : BitVec 32), (1776939221 : BitVec 32), (2609017814 : BitVec 32), (2295496738 : BitVec 32), (2058945313 : BitVec 32), (2926798794 : BitVec 32), (1545135305 : BitVec 32), (1330124605 : BitVec 32), (3173225534 : BitVec 32), (4084100981 : BitVec 32), (17165430 : BitVec 32), (307568514 : BitVec 32), (3762199681 : BitVec 32), (888469610 : BitVec 32), (3332340585 : BitVec 32), (3587147933 : BitVec 32), (665062302 : BitVec 32), (2042050490 : BitVec 32), (2346497209 : BitVec 32), (2559330125 : BitVec 32), (1793573966 : BitVec 32), (3190661285 : BitVec 32), (1279665062 : BitVec 32), (1595330642 : BitVec 32), (2910671697 : BitVec 32)]) : Vector (BitVec 32) 256) i30)
              pure (.br28 i37))
            | e => pure e) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
          | .br28 v28 => (do
            let i39 ← pure p0
            let i40 ← Zig.load (BitVec 32) 4 i39
            let i41 ← pure (Zig.shr false i40 (8 : BitVec 5))
            let i42 ← pure (v28 ^^^ i41)
            let _i43 ← Zig.store (α := BitVec 32) 4 i27 i42
            pure .br13)
          | e => pure e)
        | e => pure e) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
      | .br13 => (do
        let i45 ← pure ((← get).i)
        let i46 ← Zig.add false i45 (1 : BitVec 64)
        let _i47 ← modify (fun s => { s with i := i46 })
        pure .br6)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5 p0 p1) hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.again5) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit).run' (default : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5 hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update

structure hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalLocals where
  c : BitVec 32
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalExit where
  | ret (v : BitVec 32)

def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___final (p0 : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← pure ((p0).crc)
    let _i3 ← modify (fun s => { s with c := i2 })
    let i4 ← pure ((← get).c)
    let i5 ← pure (i4 ^^^ (4294967295 : BitVec 32))
    let i6 ← Zig.intCast false false 32 i5
    pure (.ret i6)) : Zig.M hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalExit).run' (default : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___finalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___final

structure hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashExit where
  | ret (v : BitVec 32)

def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hash (p0 : Zig.Slice) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).c
    let i2 ← Zig.callR (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___init )
    let _i3 ← Zig.store (α := hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) 4 i1 i2
    let _i4 ← Zig.callM (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update i1 p0)
    let i5 ← Zig.load (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295__) 4 i1
    let i6 ← Zig.callR (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___final i5)
    pure (.ret i6)) : Zig.MM hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashLocals hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashExit).run' { (default : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hashLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hash

structure crc32cSoftLocals where
  deriving Inhabited

inductive crc32cSoftExit where
  | ret (v : BitVec 32)

def crc32cSoft (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let i5 ← Zig.callM (hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___hash i4)
    pure (.ret i5)) : Zig.MM crc32cSoftLocals crc32cSoftExit).run' (default : crc32cSoftLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] crc32cSoft

end Crc32