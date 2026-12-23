-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace BoolCasts

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure weightLocals where
  deriving Inhabited

inductive weightExit where
  | ret (v : BitVec 64)

def weight (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.add false p0 (1 : BitVec 64)
    let i2 ← pure (i1)
    let i3 ← pure (Zig.mulWrap i2 i2)
    pure (.ret i3)) : Zig.M weightLocals weightExit).run' (default : weightLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] weight

structure fromInt__anon_af1580c5669cLocals where
  x : BitVec 129
  k : BitVec 64
  lanes : Zig.Ptr
  h : BitVec 64
  local180 : BitVec 64
  deriving Inhabited

inductive fromInt__anon_af1580c5669cExit where
  | ret (v : BitVec 64)
  | br14 (v : BitVec 129)
  | br29
  | br13
  | br8
  | br6
  | br190
  | br185
  | br182
  | rep7
  | rep183

def fromInt__anon_af1580c5669c.again183 : fromInt__anon_af1580c5669cExit → Bool
  | .rep183 => true
  | _ => false

def fromInt__anon_af1580c5669c.again7 : fromInt__anon_af1580c5669cExit → Bool
  | .rep7 => true
  | _ => false

def fromInt__anon_af1580c5669c.loop183 (i46 : Zig.Ptr) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit := do
  Zig.callM Zig.tick
  let i184 ← pure ((← get).local180)
  match ← ((do
    let i186 ← pure (i184)
    let i187 ← pure (Zig.lt false i186 (129 : BitVec 64))
    if i187 then (do
      let i189 ← Zig.callM (Zig.checkIndex (129 : BitVec 64) i184) >>= fun _ => Zig.callM (Zig.ptrProject i46 (·.elem 1 i184))
      match ← ((do
        let i191 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i189)
        if i191 then (do
          let i193 ← pure ((← get).h)
          let i194 ← Zig.callR (weight i184)
          let i195 ← pure (Zig.addWrap i193 i194)
          let _i196 ← modify (fun s => { s with h := i195 })
          pure .br190)
        else (do
          pure .br190)) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
      | .br190 => (do
        pure .br185)
      | e => pure e)
    else (do
      pure .br182)) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
  | .br185 => (do
    let i201 ← Zig.add false i184 (1 : BitVec 64) (safe := false)
    let _i202 ← modify (fun s => { s with local180 := i201 })
    pure .rep183)
  | e => pure e

def fromInt__anon_af1580c5669c.loop7 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).k)
    let i10 ← pure (i9)
    let i11 ← pure (Zig.lt false i10 (129 : BitVec 64))
    if i11 then (do
      match ← ((do
        match ← ((do
          let i15 ← pure ((← get).k)
          let i16 ← Zig.divTrunc false i15 (64 : BitVec 64)
          let i17 ← Zig.rem false i16 (2 : BitVec 64)
          let i18 ← pure (i17)
          let i19 ← pure (i18 == (0 : BitVec 64))
          if i19 then (do
            let i21 ← Zig.intCast false false 129 p0 (safe := false)
            pure (.br14 i21))
          else (do
            let i23 ← Zig.intCast false false 129 p1 (safe := false)
            pure (.br14 i23))) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
        | .br14 v14 => (do
          let i25 ← pure ((← get).x)
          let i26 ← pure ((← get).k)
          let i27 ← Zig.intCast false false 8 i26
          let i28 ← pure (Zig.lt false i27 (129 : BitVec 8))
          match ← ((do
            if i28 then (do
              pure .br29)
            else (do
              throw (.site fromInt__anon_af1580c5669cLocals 32 .overflow))) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
          | .br29 => (do
            let i34 ← pure (Zig.shl v14 i27)
            let i35 ← pure (i25 ||| i34)
            let _i36 ← modify (fun s => { s with x := i35 })
            pure .br13)
          | e => pure e)
        | e => pure e) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
      | .br13 => (do
        let i38 ← pure ((← get).k)
        let i39 ← Zig.add false i38 (64 : BitVec 64)
        let _i40 ← modify (fun s => { s with k := i39 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def fromInt__anon_af1580c5669c.part86 (i45 : Zig.Vec (Bool) 129) (i46 : Zig.Ptr) (i47 : Bool) (i48 : Bool) (i49 : Bool) (i50 : Bool) (i51 : Bool) (i52 : Bool) (i53 : Bool) (i54 : Bool) (i55 : Bool) (i56 : Bool) (i57 : Bool) (i58 : Bool) (i59 : Bool) (i60 : Bool) (i61 : Bool) (i62 : Bool) (i63 : Bool) (i64 : Bool) (i65 : Bool) (i66 : Bool) (i67 : Bool) (i68 : Bool) (i69 : Bool) (i70 : Bool) (i71 : Bool) (i72 : Bool) (i73 : Bool) (i74 : Bool) (i75 : Bool) (i76 : Bool) (i77 : Bool) (i78 : Bool) (i79 : Bool) (i80 : Bool) (i81 : Bool) (i82 : Bool) (i83 : Bool) (i84 : Bool) (i85 : Bool) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit := do
  let i86 ← Zig.callR (Zig.vindex i45.lanes (39 : BitVec 64))
  let i87 ← Zig.callR (Zig.vindex i45.lanes (40 : BitVec 64))
  let i88 ← Zig.callR (Zig.vindex i45.lanes (41 : BitVec 64))
  let i89 ← Zig.callR (Zig.vindex i45.lanes (42 : BitVec 64))
  let i90 ← Zig.callR (Zig.vindex i45.lanes (43 : BitVec 64))
  let i91 ← Zig.callR (Zig.vindex i45.lanes (44 : BitVec 64))
  let i92 ← Zig.callR (Zig.vindex i45.lanes (45 : BitVec 64))
  let i93 ← Zig.callR (Zig.vindex i45.lanes (46 : BitVec 64))
  let i94 ← Zig.callR (Zig.vindex i45.lanes (47 : BitVec 64))
  let i95 ← Zig.callR (Zig.vindex i45.lanes (48 : BitVec 64))
  let i96 ← Zig.callR (Zig.vindex i45.lanes (49 : BitVec 64))
  let i97 ← Zig.callR (Zig.vindex i45.lanes (50 : BitVec 64))
  let i98 ← Zig.callR (Zig.vindex i45.lanes (51 : BitVec 64))
  let i99 ← Zig.callR (Zig.vindex i45.lanes (52 : BitVec 64))
  let i100 ← Zig.callR (Zig.vindex i45.lanes (53 : BitVec 64))
  let i101 ← Zig.callR (Zig.vindex i45.lanes (54 : BitVec 64))
  let i102 ← Zig.callR (Zig.vindex i45.lanes (55 : BitVec 64))
  let i103 ← Zig.callR (Zig.vindex i45.lanes (56 : BitVec 64))
  let i104 ← Zig.callR (Zig.vindex i45.lanes (57 : BitVec 64))
  let i105 ← Zig.callR (Zig.vindex i45.lanes (58 : BitVec 64))
  let i106 ← Zig.callR (Zig.vindex i45.lanes (59 : BitVec 64))
  let i107 ← Zig.callR (Zig.vindex i45.lanes (60 : BitVec 64))
  let i108 ← Zig.callR (Zig.vindex i45.lanes (61 : BitVec 64))
  let i109 ← Zig.callR (Zig.vindex i45.lanes (62 : BitVec 64))
  let i110 ← Zig.callR (Zig.vindex i45.lanes (63 : BitVec 64))
  let i111 ← Zig.callR (Zig.vindex i45.lanes (64 : BitVec 64))
  let i112 ← Zig.callR (Zig.vindex i45.lanes (65 : BitVec 64))
  let i113 ← Zig.callR (Zig.vindex i45.lanes (66 : BitVec 64))
  let i114 ← Zig.callR (Zig.vindex i45.lanes (67 : BitVec 64))
  let i115 ← Zig.callR (Zig.vindex i45.lanes (68 : BitVec 64))
  let i116 ← Zig.callR (Zig.vindex i45.lanes (69 : BitVec 64))
  let i117 ← Zig.callR (Zig.vindex i45.lanes (70 : BitVec 64))
  let i118 ← Zig.callR (Zig.vindex i45.lanes (71 : BitVec 64))
  let i119 ← Zig.callR (Zig.vindex i45.lanes (72 : BitVec 64))
  let i120 ← Zig.callR (Zig.vindex i45.lanes (73 : BitVec 64))
  let i121 ← Zig.callR (Zig.vindex i45.lanes (74 : BitVec 64))
  let i122 ← Zig.callR (Zig.vindex i45.lanes (75 : BitVec 64))
  let i123 ← Zig.callR (Zig.vindex i45.lanes (76 : BitVec 64))
  let i124 ← Zig.callR (Zig.vindex i45.lanes (77 : BitVec 64))
  let i125 ← Zig.callR (Zig.vindex i45.lanes (78 : BitVec 64))
  let i126 ← Zig.callR (Zig.vindex i45.lanes (79 : BitVec 64))
  let i127 ← Zig.callR (Zig.vindex i45.lanes (80 : BitVec 64))
  let i128 ← Zig.callR (Zig.vindex i45.lanes (81 : BitVec 64))
  let i129 ← Zig.callR (Zig.vindex i45.lanes (82 : BitVec 64))
  let i130 ← Zig.callR (Zig.vindex i45.lanes (83 : BitVec 64))
  let i131 ← Zig.callR (Zig.vindex i45.lanes (84 : BitVec 64))
  let i132 ← Zig.callR (Zig.vindex i45.lanes (85 : BitVec 64))
  let i133 ← Zig.callR (Zig.vindex i45.lanes (86 : BitVec 64))
  let i134 ← Zig.callR (Zig.vindex i45.lanes (87 : BitVec 64))
  let i135 ← Zig.callR (Zig.vindex i45.lanes (88 : BitVec 64))
  let i136 ← Zig.callR (Zig.vindex i45.lanes (89 : BitVec 64))
  let i137 ← Zig.callR (Zig.vindex i45.lanes (90 : BitVec 64))
  let i138 ← Zig.callR (Zig.vindex i45.lanes (91 : BitVec 64))
  let i139 ← Zig.callR (Zig.vindex i45.lanes (92 : BitVec 64))
  let i140 ← Zig.callR (Zig.vindex i45.lanes (93 : BitVec 64))
  let i141 ← Zig.callR (Zig.vindex i45.lanes (94 : BitVec 64))
  let i142 ← Zig.callR (Zig.vindex i45.lanes (95 : BitVec 64))
  let i143 ← Zig.callR (Zig.vindex i45.lanes (96 : BitVec 64))
  let i144 ← Zig.callR (Zig.vindex i45.lanes (97 : BitVec 64))
  let i145 ← Zig.callR (Zig.vindex i45.lanes (98 : BitVec 64))
  let i146 ← Zig.callR (Zig.vindex i45.lanes (99 : BitVec 64))
  let i147 ← Zig.callR (Zig.vindex i45.lanes (100 : BitVec 64))
  let i148 ← Zig.callR (Zig.vindex i45.lanes (101 : BitVec 64))
  let i149 ← Zig.callR (Zig.vindex i45.lanes (102 : BitVec 64))
  let i150 ← Zig.callR (Zig.vindex i45.lanes (103 : BitVec 64))
  let i151 ← Zig.callR (Zig.vindex i45.lanes (104 : BitVec 64))
  let i152 ← Zig.callR (Zig.vindex i45.lanes (105 : BitVec 64))
  let i153 ← Zig.callR (Zig.vindex i45.lanes (106 : BitVec 64))
  let i154 ← Zig.callR (Zig.vindex i45.lanes (107 : BitVec 64))
  let i155 ← Zig.callR (Zig.vindex i45.lanes (108 : BitVec 64))
  let i156 ← Zig.callR (Zig.vindex i45.lanes (109 : BitVec 64))
  let i157 ← Zig.callR (Zig.vindex i45.lanes (110 : BitVec 64))
  let i158 ← Zig.callR (Zig.vindex i45.lanes (111 : BitVec 64))
  let i159 ← Zig.callR (Zig.vindex i45.lanes (112 : BitVec 64))
  let i160 ← Zig.callR (Zig.vindex i45.lanes (113 : BitVec 64))
  let i161 ← Zig.callR (Zig.vindex i45.lanes (114 : BitVec 64))
  let i162 ← Zig.callR (Zig.vindex i45.lanes (115 : BitVec 64))
  let i163 ← Zig.callR (Zig.vindex i45.lanes (116 : BitVec 64))
  let i164 ← Zig.callR (Zig.vindex i45.lanes (117 : BitVec 64))
  let i165 ← Zig.callR (Zig.vindex i45.lanes (118 : BitVec 64))
  let i166 ← Zig.callR (Zig.vindex i45.lanes (119 : BitVec 64))
  let i167 ← Zig.callR (Zig.vindex i45.lanes (120 : BitVec 64))
  let i168 ← Zig.callR (Zig.vindex i45.lanes (121 : BitVec 64))
  let i169 ← Zig.callR (Zig.vindex i45.lanes (122 : BitVec 64))
  let i170 ← Zig.callR (Zig.vindex i45.lanes (123 : BitVec 64))
  let i171 ← Zig.callR (Zig.vindex i45.lanes (124 : BitVec 64))
  let i172 ← Zig.callR (Zig.vindex i45.lanes (125 : BitVec 64))
  let i173 ← Zig.callR (Zig.vindex i45.lanes (126 : BitVec 64))
  let i174 ← Zig.callR (Zig.vindex i45.lanes (127 : BitVec 64))
  let i175 ← Zig.callR (Zig.vindex i45.lanes (128 : BitVec 64))
  let i176 ← pure ((set_option maxRecDepth 1544 in #v[i47, i48, i49, i50, i51, i52, i53, i54, i55, i56, i57, i58, i59, i60, i61, i62, i63, i64, i65, i66, i67, i68, i69, i70, i71, i72, i73, i74, i75, i76, i77, i78, i79, i80, i81, i82, i83, i84, i85, i86, i87, i88, i89, i90, i91, i92, i93, i94, i95, i96, i97, i98, i99, i100, i101, i102, i103, i104, i105, i106, i107, i108, i109, i110, i111, i112, i113, i114, i115, i116, i117, i118, i119, i120, i121, i122, i123, i124, i125, i126, i127, i128, i129, i130, i131, i132, i133, i134, i135, i136, i137, i138, i139, i140, i141, i142, i143, i144, i145, i146, i147, i148, i149, i150, i151, i152, i153, i154, i155, i156, i157, i158, i159, i160, i161, i162, i163, i164, i165, i166, i167, i168, i169, i170, i171, i172, i173, i174, i175]) : Vector (Bool) 129)
  let _i177 ← (letI : Zig.Enc (Vector (Bool) 129) := Zig.Enc.vectorWith 129 (Zig.boolEncLoose); Zig.store (α := Vector (Bool) 129) 1 i46 i176)
  let _i179 ← modify (fun s => { s with h := (0 : BitVec 64) })
  let _i181 ← modify (fun s => { s with local180 := (0 : BitVec 64) })
  match ← ((do
    Zig.loop (fromInt__anon_af1580c5669c.loop183 i46) fromInt__anon_af1580c5669c.again183) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
  | .br182 => (do
    let i204 ← pure ((← get).h)
    pure (.ret i204))
  | e => pure e

def fromInt__anon_af1580c5669c (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s46 ← Zig.allocStack 129 1
  let e ← ((do
    let _i3 ← modify (fun s => { s with x := (0 : BitVec 129) })
    let _i5 ← modify (fun s => { s with k := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (fromInt__anon_af1580c5669c.loop7 p0 p1) fromInt__anon_af1580c5669c.again7) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit) with
    | .br6 => (do
      let i44 ← pure ((← get).x)
      let i45 ← Zig.reprCast (Zig.Vec (Bool) 129) (i44 : BitVec 129)
      let i46 ← pure (← get).lanes
      let i47 ← Zig.callR (Zig.vindex i45.lanes (0 : BitVec 64))
      let i48 ← Zig.callR (Zig.vindex i45.lanes (1 : BitVec 64))
      let i49 ← Zig.callR (Zig.vindex i45.lanes (2 : BitVec 64))
      let i50 ← Zig.callR (Zig.vindex i45.lanes (3 : BitVec 64))
      let i51 ← Zig.callR (Zig.vindex i45.lanes (4 : BitVec 64))
      let i52 ← Zig.callR (Zig.vindex i45.lanes (5 : BitVec 64))
      let i53 ← Zig.callR (Zig.vindex i45.lanes (6 : BitVec 64))
      let i54 ← Zig.callR (Zig.vindex i45.lanes (7 : BitVec 64))
      let i55 ← Zig.callR (Zig.vindex i45.lanes (8 : BitVec 64))
      let i56 ← Zig.callR (Zig.vindex i45.lanes (9 : BitVec 64))
      let i57 ← Zig.callR (Zig.vindex i45.lanes (10 : BitVec 64))
      let i58 ← Zig.callR (Zig.vindex i45.lanes (11 : BitVec 64))
      let i59 ← Zig.callR (Zig.vindex i45.lanes (12 : BitVec 64))
      let i60 ← Zig.callR (Zig.vindex i45.lanes (13 : BitVec 64))
      let i61 ← Zig.callR (Zig.vindex i45.lanes (14 : BitVec 64))
      let i62 ← Zig.callR (Zig.vindex i45.lanes (15 : BitVec 64))
      let i63 ← Zig.callR (Zig.vindex i45.lanes (16 : BitVec 64))
      let i64 ← Zig.callR (Zig.vindex i45.lanes (17 : BitVec 64))
      let i65 ← Zig.callR (Zig.vindex i45.lanes (18 : BitVec 64))
      let i66 ← Zig.callR (Zig.vindex i45.lanes (19 : BitVec 64))
      let i67 ← Zig.callR (Zig.vindex i45.lanes (20 : BitVec 64))
      let i68 ← Zig.callR (Zig.vindex i45.lanes (21 : BitVec 64))
      let i69 ← Zig.callR (Zig.vindex i45.lanes (22 : BitVec 64))
      let i70 ← Zig.callR (Zig.vindex i45.lanes (23 : BitVec 64))
      let i71 ← Zig.callR (Zig.vindex i45.lanes (24 : BitVec 64))
      let i72 ← Zig.callR (Zig.vindex i45.lanes (25 : BitVec 64))
      let i73 ← Zig.callR (Zig.vindex i45.lanes (26 : BitVec 64))
      let i74 ← Zig.callR (Zig.vindex i45.lanes (27 : BitVec 64))
      let i75 ← Zig.callR (Zig.vindex i45.lanes (28 : BitVec 64))
      let i76 ← Zig.callR (Zig.vindex i45.lanes (29 : BitVec 64))
      let i77 ← Zig.callR (Zig.vindex i45.lanes (30 : BitVec 64))
      let i78 ← Zig.callR (Zig.vindex i45.lanes (31 : BitVec 64))
      let i79 ← Zig.callR (Zig.vindex i45.lanes (32 : BitVec 64))
      let i80 ← Zig.callR (Zig.vindex i45.lanes (33 : BitVec 64))
      let i81 ← Zig.callR (Zig.vindex i45.lanes (34 : BitVec 64))
      let i82 ← Zig.callR (Zig.vindex i45.lanes (35 : BitVec 64))
      let i83 ← Zig.callR (Zig.vindex i45.lanes (36 : BitVec 64))
      let i84 ← Zig.callR (Zig.vindex i45.lanes (37 : BitVec 64))
      let i85 ← Zig.callR (Zig.vindex i45.lanes (38 : BitVec 64))
      fromInt__anon_af1580c5669c.part86 i45 i46 i47 i48 i49 i50 i51 i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62 i63 i64 i65 i66 i67 i68 i69 i70 i71 i72 i73 i74 i75 i76 i77 i78 i79 i80 i81 i82 i83 i84 i85)
    | e => pure e) : Zig.MM fromInt__anon_af1580c5669cLocals fromInt__anon_af1580c5669cExit).run' { (default : fromInt__anon_af1580c5669cLocals) with lanes := s46 }
  Zig.free s46
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fromInt__anon_af1580c5669c.loop183 fromInt__anon_af1580c5669c.loop7 fromInt__anon_af1580c5669c.part86 fromInt__anon_af1580c5669c

structure fromInt129Locals where
  deriving Inhabited

inductive fromInt129Exit where
  | ret (v : BitVec 64)

def fromInt129 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (fromInt__anon_af1580c5669c p0 p1)
    pure (.ret i2)) : Zig.MM fromInt129Locals fromInt129Exit).run' (default : fromInt129Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] fromInt129

structure fromInt__anon_58f531fcb60cLocals where
  x : BitVec 257
  k : BitVec 64
  lanes : Zig.Ptr
  h : BitVec 64
  local308 : BitVec 64
  deriving Inhabited

inductive fromInt__anon_58f531fcb60cExit where
  | ret (v : BitVec 64)
  | br14 (v : BitVec 257)
  | br29
  | br13
  | br8
  | br6
  | br318
  | br313
  | br310
  | rep7
  | rep311

def fromInt__anon_58f531fcb60c.again311 : fromInt__anon_58f531fcb60cExit → Bool
  | .rep311 => true
  | _ => false

def fromInt__anon_58f531fcb60c.again7 : fromInt__anon_58f531fcb60cExit → Bool
  | .rep7 => true
  | _ => false

def fromInt__anon_58f531fcb60c.loop311 (i46 : Zig.Ptr) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit := do
  Zig.callM Zig.tick
  let i312 ← pure ((← get).local308)
  match ← ((do
    let i314 ← pure (i312)
    let i315 ← pure (Zig.lt false i314 (257 : BitVec 64))
    if i315 then (do
      let i317 ← Zig.callM (Zig.checkIndex (257 : BitVec 64) i312) >>= fun _ => Zig.callM (Zig.ptrProject i46 (·.elem 1 i312))
      match ← ((do
        let i319 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i317)
        if i319 then (do
          let i321 ← pure ((← get).h)
          let i322 ← Zig.callR (weight i312)
          let i323 ← pure (Zig.addWrap i321 i322)
          let _i324 ← modify (fun s => { s with h := i323 })
          pure .br318)
        else (do
          pure .br318)) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
      | .br318 => (do
        pure .br313)
      | e => pure e)
    else (do
      pure .br310)) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
  | .br313 => (do
    let i329 ← Zig.add false i312 (1 : BitVec 64) (safe := false)
    let _i330 ← modify (fun s => { s with local308 := i329 })
    pure .rep311)
  | e => pure e

def fromInt__anon_58f531fcb60c.loop7 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).k)
    let i10 ← pure (i9)
    let i11 ← pure (Zig.lt false i10 (257 : BitVec 64))
    if i11 then (do
      match ← ((do
        match ← ((do
          let i15 ← pure ((← get).k)
          let i16 ← Zig.divTrunc false i15 (64 : BitVec 64)
          let i17 ← Zig.rem false i16 (2 : BitVec 64)
          let i18 ← pure (i17)
          let i19 ← pure (i18 == (0 : BitVec 64))
          if i19 then (do
            let i21 ← Zig.intCast false false 257 p0 (safe := false)
            pure (.br14 i21))
          else (do
            let i23 ← Zig.intCast false false 257 p1 (safe := false)
            pure (.br14 i23))) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
        | .br14 v14 => (do
          let i25 ← pure ((← get).x)
          let i26 ← pure ((← get).k)
          let i27 ← Zig.intCast false false 9 i26
          let i28 ← pure (Zig.lt false i27 (257 : BitVec 9))
          match ← ((do
            if i28 then (do
              pure .br29)
            else (do
              throw (.site fromInt__anon_58f531fcb60cLocals 32 .overflow))) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
          | .br29 => (do
            let i34 ← pure (Zig.shl v14 i27)
            let i35 ← pure (i25 ||| i34)
            let _i36 ← modify (fun s => { s with x := i35 })
            pure .br13)
          | e => pure e)
        | e => pure e) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
      | .br13 => (do
        let i38 ← pure ((← get).k)
        let i39 ← Zig.add false i38 (64 : BitVec 64)
        let _i40 ← modify (fun s => { s with k := i39 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def fromInt__anon_58f531fcb60c.part214 (i45 : Zig.Vec (Bool) 257) (i46 : Zig.Ptr) (i47 : Bool) (i48 : Bool) (i49 : Bool) (i50 : Bool) (i51 : Bool) (i52 : Bool) (i53 : Bool) (i54 : Bool) (i55 : Bool) (i56 : Bool) (i57 : Bool) (i58 : Bool) (i59 : Bool) (i60 : Bool) (i61 : Bool) (i62 : Bool) (i63 : Bool) (i64 : Bool) (i65 : Bool) (i66 : Bool) (i67 : Bool) (i68 : Bool) (i69 : Bool) (i70 : Bool) (i71 : Bool) (i72 : Bool) (i73 : Bool) (i74 : Bool) (i75 : Bool) (i76 : Bool) (i77 : Bool) (i78 : Bool) (i79 : Bool) (i80 : Bool) (i81 : Bool) (i82 : Bool) (i83 : Bool) (i84 : Bool) (i85 : Bool) (i86 : Bool) (i87 : Bool) (i88 : Bool) (i89 : Bool) (i90 : Bool) (i91 : Bool) (i92 : Bool) (i93 : Bool) (i94 : Bool) (i95 : Bool) (i96 : Bool) (i97 : Bool) (i98 : Bool) (i99 : Bool) (i100 : Bool) (i101 : Bool) (i102 : Bool) (i103 : Bool) (i104 : Bool) (i105 : Bool) (i106 : Bool) (i107 : Bool) (i108 : Bool) (i109 : Bool) (i110 : Bool) (i111 : Bool) (i112 : Bool) (i113 : Bool) (i114 : Bool) (i115 : Bool) (i116 : Bool) (i117 : Bool) (i118 : Bool) (i119 : Bool) (i120 : Bool) (i121 : Bool) (i122 : Bool) (i123 : Bool) (i124 : Bool) (i125 : Bool) (i126 : Bool) (i127 : Bool) (i128 : Bool) (i129 : Bool) (i130 : Bool) (i131 : Bool) (i132 : Bool) (i133 : Bool) (i134 : Bool) (i135 : Bool) (i136 : Bool) (i137 : Bool) (i138 : Bool) (i139 : Bool) (i140 : Bool) (i141 : Bool) (i142 : Bool) (i143 : Bool) (i144 : Bool) (i145 : Bool) (i146 : Bool) (i147 : Bool) (i148 : Bool) (i149 : Bool) (i150 : Bool) (i151 : Bool) (i152 : Bool) (i153 : Bool) (i154 : Bool) (i155 : Bool) (i156 : Bool) (i157 : Bool) (i158 : Bool) (i159 : Bool) (i160 : Bool) (i161 : Bool) (i162 : Bool) (i163 : Bool) (i164 : Bool) (i165 : Bool) (i166 : Bool) (i167 : Bool) (i168 : Bool) (i169 : Bool) (i170 : Bool) (i171 : Bool) (i172 : Bool) (i173 : Bool) (i174 : Bool) (i175 : Bool) (i176 : Bool) (i177 : Bool) (i178 : Bool) (i179 : Bool) (i180 : Bool) (i181 : Bool) (i182 : Bool) (i183 : Bool) (i184 : Bool) (i185 : Bool) (i186 : Bool) (i187 : Bool) (i188 : Bool) (i189 : Bool) (i190 : Bool) (i191 : Bool) (i192 : Bool) (i193 : Bool) (i194 : Bool) (i195 : Bool) (i196 : Bool) (i197 : Bool) (i198 : Bool) (i199 : Bool) (i200 : Bool) (i201 : Bool) (i202 : Bool) (i203 : Bool) (i204 : Bool) (i205 : Bool) (i206 : Bool) (i207 : Bool) (i208 : Bool) (i209 : Bool) (i210 : Bool) (i211 : Bool) (i212 : Bool) (i213 : Bool) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit := do
  let i214 ← Zig.callR (Zig.vindex i45.lanes (167 : BitVec 64))
  let i215 ← Zig.callR (Zig.vindex i45.lanes (168 : BitVec 64))
  let i216 ← Zig.callR (Zig.vindex i45.lanes (169 : BitVec 64))
  let i217 ← Zig.callR (Zig.vindex i45.lanes (170 : BitVec 64))
  let i218 ← Zig.callR (Zig.vindex i45.lanes (171 : BitVec 64))
  let i219 ← Zig.callR (Zig.vindex i45.lanes (172 : BitVec 64))
  let i220 ← Zig.callR (Zig.vindex i45.lanes (173 : BitVec 64))
  let i221 ← Zig.callR (Zig.vindex i45.lanes (174 : BitVec 64))
  let i222 ← Zig.callR (Zig.vindex i45.lanes (175 : BitVec 64))
  let i223 ← Zig.callR (Zig.vindex i45.lanes (176 : BitVec 64))
  let i224 ← Zig.callR (Zig.vindex i45.lanes (177 : BitVec 64))
  let i225 ← Zig.callR (Zig.vindex i45.lanes (178 : BitVec 64))
  let i226 ← Zig.callR (Zig.vindex i45.lanes (179 : BitVec 64))
  let i227 ← Zig.callR (Zig.vindex i45.lanes (180 : BitVec 64))
  let i228 ← Zig.callR (Zig.vindex i45.lanes (181 : BitVec 64))
  let i229 ← Zig.callR (Zig.vindex i45.lanes (182 : BitVec 64))
  let i230 ← Zig.callR (Zig.vindex i45.lanes (183 : BitVec 64))
  let i231 ← Zig.callR (Zig.vindex i45.lanes (184 : BitVec 64))
  let i232 ← Zig.callR (Zig.vindex i45.lanes (185 : BitVec 64))
  let i233 ← Zig.callR (Zig.vindex i45.lanes (186 : BitVec 64))
  let i234 ← Zig.callR (Zig.vindex i45.lanes (187 : BitVec 64))
  let i235 ← Zig.callR (Zig.vindex i45.lanes (188 : BitVec 64))
  let i236 ← Zig.callR (Zig.vindex i45.lanes (189 : BitVec 64))
  let i237 ← Zig.callR (Zig.vindex i45.lanes (190 : BitVec 64))
  let i238 ← Zig.callR (Zig.vindex i45.lanes (191 : BitVec 64))
  let i239 ← Zig.callR (Zig.vindex i45.lanes (192 : BitVec 64))
  let i240 ← Zig.callR (Zig.vindex i45.lanes (193 : BitVec 64))
  let i241 ← Zig.callR (Zig.vindex i45.lanes (194 : BitVec 64))
  let i242 ← Zig.callR (Zig.vindex i45.lanes (195 : BitVec 64))
  let i243 ← Zig.callR (Zig.vindex i45.lanes (196 : BitVec 64))
  let i244 ← Zig.callR (Zig.vindex i45.lanes (197 : BitVec 64))
  let i245 ← Zig.callR (Zig.vindex i45.lanes (198 : BitVec 64))
  let i246 ← Zig.callR (Zig.vindex i45.lanes (199 : BitVec 64))
  let i247 ← Zig.callR (Zig.vindex i45.lanes (200 : BitVec 64))
  let i248 ← Zig.callR (Zig.vindex i45.lanes (201 : BitVec 64))
  let i249 ← Zig.callR (Zig.vindex i45.lanes (202 : BitVec 64))
  let i250 ← Zig.callR (Zig.vindex i45.lanes (203 : BitVec 64))
  let i251 ← Zig.callR (Zig.vindex i45.lanes (204 : BitVec 64))
  let i252 ← Zig.callR (Zig.vindex i45.lanes (205 : BitVec 64))
  let i253 ← Zig.callR (Zig.vindex i45.lanes (206 : BitVec 64))
  let i254 ← Zig.callR (Zig.vindex i45.lanes (207 : BitVec 64))
  let i255 ← Zig.callR (Zig.vindex i45.lanes (208 : BitVec 64))
  let i256 ← Zig.callR (Zig.vindex i45.lanes (209 : BitVec 64))
  let i257 ← Zig.callR (Zig.vindex i45.lanes (210 : BitVec 64))
  let i258 ← Zig.callR (Zig.vindex i45.lanes (211 : BitVec 64))
  let i259 ← Zig.callR (Zig.vindex i45.lanes (212 : BitVec 64))
  let i260 ← Zig.callR (Zig.vindex i45.lanes (213 : BitVec 64))
  let i261 ← Zig.callR (Zig.vindex i45.lanes (214 : BitVec 64))
  let i262 ← Zig.callR (Zig.vindex i45.lanes (215 : BitVec 64))
  let i263 ← Zig.callR (Zig.vindex i45.lanes (216 : BitVec 64))
  let i264 ← Zig.callR (Zig.vindex i45.lanes (217 : BitVec 64))
  let i265 ← Zig.callR (Zig.vindex i45.lanes (218 : BitVec 64))
  let i266 ← Zig.callR (Zig.vindex i45.lanes (219 : BitVec 64))
  let i267 ← Zig.callR (Zig.vindex i45.lanes (220 : BitVec 64))
  let i268 ← Zig.callR (Zig.vindex i45.lanes (221 : BitVec 64))
  let i269 ← Zig.callR (Zig.vindex i45.lanes (222 : BitVec 64))
  let i270 ← Zig.callR (Zig.vindex i45.lanes (223 : BitVec 64))
  let i271 ← Zig.callR (Zig.vindex i45.lanes (224 : BitVec 64))
  let i272 ← Zig.callR (Zig.vindex i45.lanes (225 : BitVec 64))
  let i273 ← Zig.callR (Zig.vindex i45.lanes (226 : BitVec 64))
  let i274 ← Zig.callR (Zig.vindex i45.lanes (227 : BitVec 64))
  let i275 ← Zig.callR (Zig.vindex i45.lanes (228 : BitVec 64))
  let i276 ← Zig.callR (Zig.vindex i45.lanes (229 : BitVec 64))
  let i277 ← Zig.callR (Zig.vindex i45.lanes (230 : BitVec 64))
  let i278 ← Zig.callR (Zig.vindex i45.lanes (231 : BitVec 64))
  let i279 ← Zig.callR (Zig.vindex i45.lanes (232 : BitVec 64))
  let i280 ← Zig.callR (Zig.vindex i45.lanes (233 : BitVec 64))
  let i281 ← Zig.callR (Zig.vindex i45.lanes (234 : BitVec 64))
  let i282 ← Zig.callR (Zig.vindex i45.lanes (235 : BitVec 64))
  let i283 ← Zig.callR (Zig.vindex i45.lanes (236 : BitVec 64))
  let i284 ← Zig.callR (Zig.vindex i45.lanes (237 : BitVec 64))
  let i285 ← Zig.callR (Zig.vindex i45.lanes (238 : BitVec 64))
  let i286 ← Zig.callR (Zig.vindex i45.lanes (239 : BitVec 64))
  let i287 ← Zig.callR (Zig.vindex i45.lanes (240 : BitVec 64))
  let i288 ← Zig.callR (Zig.vindex i45.lanes (241 : BitVec 64))
  let i289 ← Zig.callR (Zig.vindex i45.lanes (242 : BitVec 64))
  let i290 ← Zig.callR (Zig.vindex i45.lanes (243 : BitVec 64))
  let i291 ← Zig.callR (Zig.vindex i45.lanes (244 : BitVec 64))
  let i292 ← Zig.callR (Zig.vindex i45.lanes (245 : BitVec 64))
  let i293 ← Zig.callR (Zig.vindex i45.lanes (246 : BitVec 64))
  let i294 ← Zig.callR (Zig.vindex i45.lanes (247 : BitVec 64))
  let i295 ← Zig.callR (Zig.vindex i45.lanes (248 : BitVec 64))
  let i296 ← Zig.callR (Zig.vindex i45.lanes (249 : BitVec 64))
  let i297 ← Zig.callR (Zig.vindex i45.lanes (250 : BitVec 64))
  let i298 ← Zig.callR (Zig.vindex i45.lanes (251 : BitVec 64))
  let i299 ← Zig.callR (Zig.vindex i45.lanes (252 : BitVec 64))
  let i300 ← Zig.callR (Zig.vindex i45.lanes (253 : BitVec 64))
  let i301 ← Zig.callR (Zig.vindex i45.lanes (254 : BitVec 64))
  let i302 ← Zig.callR (Zig.vindex i45.lanes (255 : BitVec 64))
  let i303 ← Zig.callR (Zig.vindex i45.lanes (256 : BitVec 64))
  let i304 ← pure ((set_option maxRecDepth 2568 in #v[i47, i48, i49, i50, i51, i52, i53, i54, i55, i56, i57, i58, i59, i60, i61, i62, i63, i64, i65, i66, i67, i68, i69, i70, i71, i72, i73, i74, i75, i76, i77, i78, i79, i80, i81, i82, i83, i84, i85, i86, i87, i88, i89, i90, i91, i92, i93, i94, i95, i96, i97, i98, i99, i100, i101, i102, i103, i104, i105, i106, i107, i108, i109, i110, i111, i112, i113, i114, i115, i116, i117, i118, i119, i120, i121, i122, i123, i124, i125, i126, i127, i128, i129, i130, i131, i132, i133, i134, i135, i136, i137, i138, i139, i140, i141, i142, i143, i144, i145, i146, i147, i148, i149, i150, i151, i152, i153, i154, i155, i156, i157, i158, i159, i160, i161, i162, i163, i164, i165, i166, i167, i168, i169, i170, i171, i172, i173, i174, i175, i176, i177, i178, i179, i180, i181, i182, i183, i184, i185, i186, i187, i188, i189, i190, i191, i192, i193, i194, i195, i196, i197, i198, i199, i200, i201, i202, i203, i204, i205, i206, i207, i208, i209, i210, i211, i212, i213, i214, i215, i216, i217, i218, i219, i220, i221, i222, i223, i224, i225, i226, i227, i228, i229, i230, i231, i232, i233, i234, i235, i236, i237, i238, i239, i240, i241, i242, i243, i244, i245, i246, i247, i248, i249, i250, i251, i252, i253, i254, i255, i256, i257, i258, i259, i260, i261, i262, i263, i264, i265, i266, i267, i268, i269, i270, i271, i272, i273, i274, i275, i276, i277, i278, i279, i280, i281, i282, i283, i284, i285, i286, i287, i288, i289, i290, i291, i292, i293, i294, i295, i296, i297, i298, i299, i300, i301, i302, i303]) : Vector (Bool) 257)
  let _i305 ← (letI : Zig.Enc (Vector (Bool) 257) := Zig.Enc.vectorWith 257 (Zig.boolEncLoose); Zig.store (α := Vector (Bool) 257) 1 i46 i304)
  let _i307 ← modify (fun s => { s with h := (0 : BitVec 64) })
  let _i309 ← modify (fun s => { s with local308 := (0 : BitVec 64) })
  match ← ((do
    Zig.loop (fromInt__anon_58f531fcb60c.loop311 i46) fromInt__anon_58f531fcb60c.again311) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
  | .br310 => (do
    let i332 ← pure ((← get).h)
    pure (.ret i332))
  | e => pure e

def fromInt__anon_58f531fcb60c.part117 (i45 : Zig.Vec (Bool) 257) (i46 : Zig.Ptr) (i47 : Bool) (i48 : Bool) (i49 : Bool) (i50 : Bool) (i51 : Bool) (i52 : Bool) (i53 : Bool) (i54 : Bool) (i55 : Bool) (i56 : Bool) (i57 : Bool) (i58 : Bool) (i59 : Bool) (i60 : Bool) (i61 : Bool) (i62 : Bool) (i63 : Bool) (i64 : Bool) (i65 : Bool) (i66 : Bool) (i67 : Bool) (i68 : Bool) (i69 : Bool) (i70 : Bool) (i71 : Bool) (i72 : Bool) (i73 : Bool) (i74 : Bool) (i75 : Bool) (i76 : Bool) (i77 : Bool) (i78 : Bool) (i79 : Bool) (i80 : Bool) (i81 : Bool) (i82 : Bool) (i83 : Bool) (i84 : Bool) (i85 : Bool) (i86 : Bool) (i87 : Bool) (i88 : Bool) (i89 : Bool) (i90 : Bool) (i91 : Bool) (i92 : Bool) (i93 : Bool) (i94 : Bool) (i95 : Bool) (i96 : Bool) (i97 : Bool) (i98 : Bool) (i99 : Bool) (i100 : Bool) (i101 : Bool) (i102 : Bool) (i103 : Bool) (i104 : Bool) (i105 : Bool) (i106 : Bool) (i107 : Bool) (i108 : Bool) (i109 : Bool) (i110 : Bool) (i111 : Bool) (i112 : Bool) (i113 : Bool) (i114 : Bool) (i115 : Bool) (i116 : Bool) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit := do
  let i117 ← Zig.callR (Zig.vindex i45.lanes (70 : BitVec 64))
  let i118 ← Zig.callR (Zig.vindex i45.lanes (71 : BitVec 64))
  let i119 ← Zig.callR (Zig.vindex i45.lanes (72 : BitVec 64))
  let i120 ← Zig.callR (Zig.vindex i45.lanes (73 : BitVec 64))
  let i121 ← Zig.callR (Zig.vindex i45.lanes (74 : BitVec 64))
  let i122 ← Zig.callR (Zig.vindex i45.lanes (75 : BitVec 64))
  let i123 ← Zig.callR (Zig.vindex i45.lanes (76 : BitVec 64))
  let i124 ← Zig.callR (Zig.vindex i45.lanes (77 : BitVec 64))
  let i125 ← Zig.callR (Zig.vindex i45.lanes (78 : BitVec 64))
  let i126 ← Zig.callR (Zig.vindex i45.lanes (79 : BitVec 64))
  let i127 ← Zig.callR (Zig.vindex i45.lanes (80 : BitVec 64))
  let i128 ← Zig.callR (Zig.vindex i45.lanes (81 : BitVec 64))
  let i129 ← Zig.callR (Zig.vindex i45.lanes (82 : BitVec 64))
  let i130 ← Zig.callR (Zig.vindex i45.lanes (83 : BitVec 64))
  let i131 ← Zig.callR (Zig.vindex i45.lanes (84 : BitVec 64))
  let i132 ← Zig.callR (Zig.vindex i45.lanes (85 : BitVec 64))
  let i133 ← Zig.callR (Zig.vindex i45.lanes (86 : BitVec 64))
  let i134 ← Zig.callR (Zig.vindex i45.lanes (87 : BitVec 64))
  let i135 ← Zig.callR (Zig.vindex i45.lanes (88 : BitVec 64))
  let i136 ← Zig.callR (Zig.vindex i45.lanes (89 : BitVec 64))
  let i137 ← Zig.callR (Zig.vindex i45.lanes (90 : BitVec 64))
  let i138 ← Zig.callR (Zig.vindex i45.lanes (91 : BitVec 64))
  let i139 ← Zig.callR (Zig.vindex i45.lanes (92 : BitVec 64))
  let i140 ← Zig.callR (Zig.vindex i45.lanes (93 : BitVec 64))
  let i141 ← Zig.callR (Zig.vindex i45.lanes (94 : BitVec 64))
  let i142 ← Zig.callR (Zig.vindex i45.lanes (95 : BitVec 64))
  let i143 ← Zig.callR (Zig.vindex i45.lanes (96 : BitVec 64))
  let i144 ← Zig.callR (Zig.vindex i45.lanes (97 : BitVec 64))
  let i145 ← Zig.callR (Zig.vindex i45.lanes (98 : BitVec 64))
  let i146 ← Zig.callR (Zig.vindex i45.lanes (99 : BitVec 64))
  let i147 ← Zig.callR (Zig.vindex i45.lanes (100 : BitVec 64))
  let i148 ← Zig.callR (Zig.vindex i45.lanes (101 : BitVec 64))
  let i149 ← Zig.callR (Zig.vindex i45.lanes (102 : BitVec 64))
  let i150 ← Zig.callR (Zig.vindex i45.lanes (103 : BitVec 64))
  let i151 ← Zig.callR (Zig.vindex i45.lanes (104 : BitVec 64))
  let i152 ← Zig.callR (Zig.vindex i45.lanes (105 : BitVec 64))
  let i153 ← Zig.callR (Zig.vindex i45.lanes (106 : BitVec 64))
  let i154 ← Zig.callR (Zig.vindex i45.lanes (107 : BitVec 64))
  let i155 ← Zig.callR (Zig.vindex i45.lanes (108 : BitVec 64))
  let i156 ← Zig.callR (Zig.vindex i45.lanes (109 : BitVec 64))
  let i157 ← Zig.callR (Zig.vindex i45.lanes (110 : BitVec 64))
  let i158 ← Zig.callR (Zig.vindex i45.lanes (111 : BitVec 64))
  let i159 ← Zig.callR (Zig.vindex i45.lanes (112 : BitVec 64))
  let i160 ← Zig.callR (Zig.vindex i45.lanes (113 : BitVec 64))
  let i161 ← Zig.callR (Zig.vindex i45.lanes (114 : BitVec 64))
  let i162 ← Zig.callR (Zig.vindex i45.lanes (115 : BitVec 64))
  let i163 ← Zig.callR (Zig.vindex i45.lanes (116 : BitVec 64))
  let i164 ← Zig.callR (Zig.vindex i45.lanes (117 : BitVec 64))
  let i165 ← Zig.callR (Zig.vindex i45.lanes (118 : BitVec 64))
  let i166 ← Zig.callR (Zig.vindex i45.lanes (119 : BitVec 64))
  let i167 ← Zig.callR (Zig.vindex i45.lanes (120 : BitVec 64))
  let i168 ← Zig.callR (Zig.vindex i45.lanes (121 : BitVec 64))
  let i169 ← Zig.callR (Zig.vindex i45.lanes (122 : BitVec 64))
  let i170 ← Zig.callR (Zig.vindex i45.lanes (123 : BitVec 64))
  let i171 ← Zig.callR (Zig.vindex i45.lanes (124 : BitVec 64))
  let i172 ← Zig.callR (Zig.vindex i45.lanes (125 : BitVec 64))
  let i173 ← Zig.callR (Zig.vindex i45.lanes (126 : BitVec 64))
  let i174 ← Zig.callR (Zig.vindex i45.lanes (127 : BitVec 64))
  let i175 ← Zig.callR (Zig.vindex i45.lanes (128 : BitVec 64))
  let i176 ← Zig.callR (Zig.vindex i45.lanes (129 : BitVec 64))
  let i177 ← Zig.callR (Zig.vindex i45.lanes (130 : BitVec 64))
  let i178 ← Zig.callR (Zig.vindex i45.lanes (131 : BitVec 64))
  let i179 ← Zig.callR (Zig.vindex i45.lanes (132 : BitVec 64))
  let i180 ← Zig.callR (Zig.vindex i45.lanes (133 : BitVec 64))
  let i181 ← Zig.callR (Zig.vindex i45.lanes (134 : BitVec 64))
  let i182 ← Zig.callR (Zig.vindex i45.lanes (135 : BitVec 64))
  let i183 ← Zig.callR (Zig.vindex i45.lanes (136 : BitVec 64))
  let i184 ← Zig.callR (Zig.vindex i45.lanes (137 : BitVec 64))
  let i185 ← Zig.callR (Zig.vindex i45.lanes (138 : BitVec 64))
  let i186 ← Zig.callR (Zig.vindex i45.lanes (139 : BitVec 64))
  let i187 ← Zig.callR (Zig.vindex i45.lanes (140 : BitVec 64))
  let i188 ← Zig.callR (Zig.vindex i45.lanes (141 : BitVec 64))
  let i189 ← Zig.callR (Zig.vindex i45.lanes (142 : BitVec 64))
  let i190 ← Zig.callR (Zig.vindex i45.lanes (143 : BitVec 64))
  let i191 ← Zig.callR (Zig.vindex i45.lanes (144 : BitVec 64))
  let i192 ← Zig.callR (Zig.vindex i45.lanes (145 : BitVec 64))
  let i193 ← Zig.callR (Zig.vindex i45.lanes (146 : BitVec 64))
  let i194 ← Zig.callR (Zig.vindex i45.lanes (147 : BitVec 64))
  let i195 ← Zig.callR (Zig.vindex i45.lanes (148 : BitVec 64))
  let i196 ← Zig.callR (Zig.vindex i45.lanes (149 : BitVec 64))
  let i197 ← Zig.callR (Zig.vindex i45.lanes (150 : BitVec 64))
  let i198 ← Zig.callR (Zig.vindex i45.lanes (151 : BitVec 64))
  let i199 ← Zig.callR (Zig.vindex i45.lanes (152 : BitVec 64))
  let i200 ← Zig.callR (Zig.vindex i45.lanes (153 : BitVec 64))
  let i201 ← Zig.callR (Zig.vindex i45.lanes (154 : BitVec 64))
  let i202 ← Zig.callR (Zig.vindex i45.lanes (155 : BitVec 64))
  let i203 ← Zig.callR (Zig.vindex i45.lanes (156 : BitVec 64))
  let i204 ← Zig.callR (Zig.vindex i45.lanes (157 : BitVec 64))
  let i205 ← Zig.callR (Zig.vindex i45.lanes (158 : BitVec 64))
  let i206 ← Zig.callR (Zig.vindex i45.lanes (159 : BitVec 64))
  let i207 ← Zig.callR (Zig.vindex i45.lanes (160 : BitVec 64))
  let i208 ← Zig.callR (Zig.vindex i45.lanes (161 : BitVec 64))
  let i209 ← Zig.callR (Zig.vindex i45.lanes (162 : BitVec 64))
  let i210 ← Zig.callR (Zig.vindex i45.lanes (163 : BitVec 64))
  let i211 ← Zig.callR (Zig.vindex i45.lanes (164 : BitVec 64))
  let i212 ← Zig.callR (Zig.vindex i45.lanes (165 : BitVec 64))
  let i213 ← Zig.callR (Zig.vindex i45.lanes (166 : BitVec 64))
  fromInt__anon_58f531fcb60c.part214 i45 i46 i47 i48 i49 i50 i51 i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62 i63 i64 i65 i66 i67 i68 i69 i70 i71 i72 i73 i74 i75 i76 i77 i78 i79 i80 i81 i82 i83 i84 i85 i86 i87 i88 i89 i90 i91 i92 i93 i94 i95 i96 i97 i98 i99 i100 i101 i102 i103 i104 i105 i106 i107 i108 i109 i110 i111 i112 i113 i114 i115 i116 i117 i118 i119 i120 i121 i122 i123 i124 i125 i126 i127 i128 i129 i130 i131 i132 i133 i134 i135 i136 i137 i138 i139 i140 i141 i142 i143 i144 i145 i146 i147 i148 i149 i150 i151 i152 i153 i154 i155 i156 i157 i158 i159 i160 i161 i162 i163 i164 i165 i166 i167 i168 i169 i170 i171 i172 i173 i174 i175 i176 i177 i178 i179 i180 i181 i182 i183 i184 i185 i186 i187 i188 i189 i190 i191 i192 i193 i194 i195 i196 i197 i198 i199 i200 i201 i202 i203 i204 i205 i206 i207 i208 i209 i210 i211 i212 i213

def fromInt__anon_58f531fcb60c (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s46 ← Zig.allocStack 257 1
  let e ← ((do
    let _i3 ← modify (fun s => { s with x := (0 : BitVec 257) })
    let _i5 ← modify (fun s => { s with k := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (fromInt__anon_58f531fcb60c.loop7 p0 p1) fromInt__anon_58f531fcb60c.again7) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit) with
    | .br6 => (do
      let i44 ← pure ((← get).x)
      let i45 ← Zig.reprCast (Zig.Vec (Bool) 257) (i44 : BitVec 257)
      let i46 ← pure (← get).lanes
      let i47 ← Zig.callR (Zig.vindex i45.lanes (0 : BitVec 64))
      let i48 ← Zig.callR (Zig.vindex i45.lanes (1 : BitVec 64))
      let i49 ← Zig.callR (Zig.vindex i45.lanes (2 : BitVec 64))
      let i50 ← Zig.callR (Zig.vindex i45.lanes (3 : BitVec 64))
      let i51 ← Zig.callR (Zig.vindex i45.lanes (4 : BitVec 64))
      let i52 ← Zig.callR (Zig.vindex i45.lanes (5 : BitVec 64))
      let i53 ← Zig.callR (Zig.vindex i45.lanes (6 : BitVec 64))
      let i54 ← Zig.callR (Zig.vindex i45.lanes (7 : BitVec 64))
      let i55 ← Zig.callR (Zig.vindex i45.lanes (8 : BitVec 64))
      let i56 ← Zig.callR (Zig.vindex i45.lanes (9 : BitVec 64))
      let i57 ← Zig.callR (Zig.vindex i45.lanes (10 : BitVec 64))
      let i58 ← Zig.callR (Zig.vindex i45.lanes (11 : BitVec 64))
      let i59 ← Zig.callR (Zig.vindex i45.lanes (12 : BitVec 64))
      let i60 ← Zig.callR (Zig.vindex i45.lanes (13 : BitVec 64))
      let i61 ← Zig.callR (Zig.vindex i45.lanes (14 : BitVec 64))
      let i62 ← Zig.callR (Zig.vindex i45.lanes (15 : BitVec 64))
      let i63 ← Zig.callR (Zig.vindex i45.lanes (16 : BitVec 64))
      let i64 ← Zig.callR (Zig.vindex i45.lanes (17 : BitVec 64))
      let i65 ← Zig.callR (Zig.vindex i45.lanes (18 : BitVec 64))
      let i66 ← Zig.callR (Zig.vindex i45.lanes (19 : BitVec 64))
      let i67 ← Zig.callR (Zig.vindex i45.lanes (20 : BitVec 64))
      let i68 ← Zig.callR (Zig.vindex i45.lanes (21 : BitVec 64))
      let i69 ← Zig.callR (Zig.vindex i45.lanes (22 : BitVec 64))
      let i70 ← Zig.callR (Zig.vindex i45.lanes (23 : BitVec 64))
      let i71 ← Zig.callR (Zig.vindex i45.lanes (24 : BitVec 64))
      let i72 ← Zig.callR (Zig.vindex i45.lanes (25 : BitVec 64))
      let i73 ← Zig.callR (Zig.vindex i45.lanes (26 : BitVec 64))
      let i74 ← Zig.callR (Zig.vindex i45.lanes (27 : BitVec 64))
      let i75 ← Zig.callR (Zig.vindex i45.lanes (28 : BitVec 64))
      let i76 ← Zig.callR (Zig.vindex i45.lanes (29 : BitVec 64))
      let i77 ← Zig.callR (Zig.vindex i45.lanes (30 : BitVec 64))
      let i78 ← Zig.callR (Zig.vindex i45.lanes (31 : BitVec 64))
      let i79 ← Zig.callR (Zig.vindex i45.lanes (32 : BitVec 64))
      let i80 ← Zig.callR (Zig.vindex i45.lanes (33 : BitVec 64))
      let i81 ← Zig.callR (Zig.vindex i45.lanes (34 : BitVec 64))
      let i82 ← Zig.callR (Zig.vindex i45.lanes (35 : BitVec 64))
      let i83 ← Zig.callR (Zig.vindex i45.lanes (36 : BitVec 64))
      let i84 ← Zig.callR (Zig.vindex i45.lanes (37 : BitVec 64))
      let i85 ← Zig.callR (Zig.vindex i45.lanes (38 : BitVec 64))
      let i86 ← Zig.callR (Zig.vindex i45.lanes (39 : BitVec 64))
      let i87 ← Zig.callR (Zig.vindex i45.lanes (40 : BitVec 64))
      let i88 ← Zig.callR (Zig.vindex i45.lanes (41 : BitVec 64))
      let i89 ← Zig.callR (Zig.vindex i45.lanes (42 : BitVec 64))
      let i90 ← Zig.callR (Zig.vindex i45.lanes (43 : BitVec 64))
      let i91 ← Zig.callR (Zig.vindex i45.lanes (44 : BitVec 64))
      let i92 ← Zig.callR (Zig.vindex i45.lanes (45 : BitVec 64))
      let i93 ← Zig.callR (Zig.vindex i45.lanes (46 : BitVec 64))
      let i94 ← Zig.callR (Zig.vindex i45.lanes (47 : BitVec 64))
      let i95 ← Zig.callR (Zig.vindex i45.lanes (48 : BitVec 64))
      let i96 ← Zig.callR (Zig.vindex i45.lanes (49 : BitVec 64))
      let i97 ← Zig.callR (Zig.vindex i45.lanes (50 : BitVec 64))
      let i98 ← Zig.callR (Zig.vindex i45.lanes (51 : BitVec 64))
      let i99 ← Zig.callR (Zig.vindex i45.lanes (52 : BitVec 64))
      let i100 ← Zig.callR (Zig.vindex i45.lanes (53 : BitVec 64))
      let i101 ← Zig.callR (Zig.vindex i45.lanes (54 : BitVec 64))
      let i102 ← Zig.callR (Zig.vindex i45.lanes (55 : BitVec 64))
      let i103 ← Zig.callR (Zig.vindex i45.lanes (56 : BitVec 64))
      let i104 ← Zig.callR (Zig.vindex i45.lanes (57 : BitVec 64))
      let i105 ← Zig.callR (Zig.vindex i45.lanes (58 : BitVec 64))
      let i106 ← Zig.callR (Zig.vindex i45.lanes (59 : BitVec 64))
      let i107 ← Zig.callR (Zig.vindex i45.lanes (60 : BitVec 64))
      let i108 ← Zig.callR (Zig.vindex i45.lanes (61 : BitVec 64))
      let i109 ← Zig.callR (Zig.vindex i45.lanes (62 : BitVec 64))
      let i110 ← Zig.callR (Zig.vindex i45.lanes (63 : BitVec 64))
      let i111 ← Zig.callR (Zig.vindex i45.lanes (64 : BitVec 64))
      let i112 ← Zig.callR (Zig.vindex i45.lanes (65 : BitVec 64))
      let i113 ← Zig.callR (Zig.vindex i45.lanes (66 : BitVec 64))
      let i114 ← Zig.callR (Zig.vindex i45.lanes (67 : BitVec 64))
      let i115 ← Zig.callR (Zig.vindex i45.lanes (68 : BitVec 64))
      let i116 ← Zig.callR (Zig.vindex i45.lanes (69 : BitVec 64))
      fromInt__anon_58f531fcb60c.part117 i45 i46 i47 i48 i49 i50 i51 i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62 i63 i64 i65 i66 i67 i68 i69 i70 i71 i72 i73 i74 i75 i76 i77 i78 i79 i80 i81 i82 i83 i84 i85 i86 i87 i88 i89 i90 i91 i92 i93 i94 i95 i96 i97 i98 i99 i100 i101 i102 i103 i104 i105 i106 i107 i108 i109 i110 i111 i112 i113 i114 i115 i116)
    | e => pure e) : Zig.MM fromInt__anon_58f531fcb60cLocals fromInt__anon_58f531fcb60cExit).run' { (default : fromInt__anon_58f531fcb60cLocals) with lanes := s46 }
  Zig.free s46
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fromInt__anon_58f531fcb60c.loop311 fromInt__anon_58f531fcb60c.loop7 fromInt__anon_58f531fcb60c.part214 fromInt__anon_58f531fcb60c.part117 fromInt__anon_58f531fcb60c

structure fromInt257Locals where
  deriving Inhabited

inductive fromInt257Exit where
  | ret (v : BitVec 64)

def fromInt257 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (fromInt__anon_58f531fcb60c p0 p1)
    pure (.ret i2)) : Zig.MM fromInt257Locals fromInt257Exit).run' (default : fromInt257Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] fromInt257

structure fromInt__anon_33b535f5b1a3Locals where
  x : BitVec 65
  k : BitVec 64
  lanes : Zig.Ptr
  h : BitVec 64
  local116 : BitVec 64
  deriving Inhabited

inductive fromInt__anon_33b535f5b1a3Exit where
  | ret (v : BitVec 64)
  | br14 (v : BitVec 65)
  | br29
  | br13
  | br8
  | br6
  | br126
  | br121
  | br118
  | rep7
  | rep119

def fromInt__anon_33b535f5b1a3.again119 : fromInt__anon_33b535f5b1a3Exit → Bool
  | .rep119 => true
  | _ => false

def fromInt__anon_33b535f5b1a3.again7 : fromInt__anon_33b535f5b1a3Exit → Bool
  | .rep7 => true
  | _ => false

def fromInt__anon_33b535f5b1a3.loop119 (i46 : Zig.Ptr) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit := do
  Zig.callM Zig.tick
  let i120 ← pure ((← get).local116)
  match ← ((do
    let i122 ← pure (i120)
    let i123 ← pure (Zig.lt false i122 (65 : BitVec 64))
    if i123 then (do
      let i125 ← Zig.callM (Zig.checkIndex (65 : BitVec 64) i120) >>= fun _ => Zig.callM (Zig.ptrProject i46 (·.elem 1 i120))
      match ← ((do
        let i127 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i125)
        if i127 then (do
          let i129 ← pure ((← get).h)
          let i130 ← Zig.callR (weight i120)
          let i131 ← pure (Zig.addWrap i129 i130)
          let _i132 ← modify (fun s => { s with h := i131 })
          pure .br126)
        else (do
          pure .br126)) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
      | .br126 => (do
        pure .br121)
      | e => pure e)
    else (do
      pure .br118)) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
  | .br121 => (do
    let i137 ← Zig.add false i120 (1 : BitVec 64) (safe := false)
    let _i138 ← modify (fun s => { s with local116 := i137 })
    pure .rep119)
  | e => pure e

def fromInt__anon_33b535f5b1a3.loop7 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).k)
    let i10 ← pure (i9)
    let i11 ← pure (Zig.lt false i10 (65 : BitVec 64))
    if i11 then (do
      match ← ((do
        match ← ((do
          let i15 ← pure ((← get).k)
          let i16 ← Zig.divTrunc false i15 (64 : BitVec 64)
          let i17 ← Zig.rem false i16 (2 : BitVec 64)
          let i18 ← pure (i17)
          let i19 ← pure (i18 == (0 : BitVec 64))
          if i19 then (do
            let i21 ← Zig.intCast false false 65 p0 (safe := false)
            pure (.br14 i21))
          else (do
            let i23 ← Zig.intCast false false 65 p1 (safe := false)
            pure (.br14 i23))) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
        | .br14 v14 => (do
          let i25 ← pure ((← get).x)
          let i26 ← pure ((← get).k)
          let i27 ← Zig.intCast false false 7 i26
          let i28 ← pure (Zig.lt false i27 (65 : BitVec 7))
          match ← ((do
            if i28 then (do
              pure .br29)
            else (do
              throw (.site fromInt__anon_33b535f5b1a3Locals 32 .overflow))) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
          | .br29 => (do
            let i34 ← pure (Zig.shl v14 i27)
            let i35 ← pure (i25 ||| i34)
            let _i36 ← modify (fun s => { s with x := i35 })
            pure .br13)
          | e => pure e)
        | e => pure e) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
      | .br13 => (do
        let i38 ← pure ((← get).k)
        let i39 ← Zig.add false i38 (64 : BitVec 64)
        let _i40 ← modify (fun s => { s with k := i39 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def fromInt__anon_33b535f5b1a3 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s46 ← Zig.allocStack 65 1
  let e ← ((do
    let _i3 ← modify (fun s => { s with x := (0 : BitVec 65) })
    let _i5 ← modify (fun s => { s with k := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (fromInt__anon_33b535f5b1a3.loop7 p0 p1) fromInt__anon_33b535f5b1a3.again7) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
    | .br6 => (do
      let i44 ← pure ((← get).x)
      let i45 ← Zig.reprCast (Zig.Vec (Bool) 65) (i44 : BitVec 65)
      let i46 ← pure (← get).lanes
      let i47 ← Zig.callR (Zig.vindex i45.lanes (0 : BitVec 64))
      let i48 ← Zig.callR (Zig.vindex i45.lanes (1 : BitVec 64))
      let i49 ← Zig.callR (Zig.vindex i45.lanes (2 : BitVec 64))
      let i50 ← Zig.callR (Zig.vindex i45.lanes (3 : BitVec 64))
      let i51 ← Zig.callR (Zig.vindex i45.lanes (4 : BitVec 64))
      let i52 ← Zig.callR (Zig.vindex i45.lanes (5 : BitVec 64))
      let i53 ← Zig.callR (Zig.vindex i45.lanes (6 : BitVec 64))
      let i54 ← Zig.callR (Zig.vindex i45.lanes (7 : BitVec 64))
      let i55 ← Zig.callR (Zig.vindex i45.lanes (8 : BitVec 64))
      let i56 ← Zig.callR (Zig.vindex i45.lanes (9 : BitVec 64))
      let i57 ← Zig.callR (Zig.vindex i45.lanes (10 : BitVec 64))
      let i58 ← Zig.callR (Zig.vindex i45.lanes (11 : BitVec 64))
      let i59 ← Zig.callR (Zig.vindex i45.lanes (12 : BitVec 64))
      let i60 ← Zig.callR (Zig.vindex i45.lanes (13 : BitVec 64))
      let i61 ← Zig.callR (Zig.vindex i45.lanes (14 : BitVec 64))
      let i62 ← Zig.callR (Zig.vindex i45.lanes (15 : BitVec 64))
      let i63 ← Zig.callR (Zig.vindex i45.lanes (16 : BitVec 64))
      let i64 ← Zig.callR (Zig.vindex i45.lanes (17 : BitVec 64))
      let i65 ← Zig.callR (Zig.vindex i45.lanes (18 : BitVec 64))
      let i66 ← Zig.callR (Zig.vindex i45.lanes (19 : BitVec 64))
      let i67 ← Zig.callR (Zig.vindex i45.lanes (20 : BitVec 64))
      let i68 ← Zig.callR (Zig.vindex i45.lanes (21 : BitVec 64))
      let i69 ← Zig.callR (Zig.vindex i45.lanes (22 : BitVec 64))
      let i70 ← Zig.callR (Zig.vindex i45.lanes (23 : BitVec 64))
      let i71 ← Zig.callR (Zig.vindex i45.lanes (24 : BitVec 64))
      let i72 ← Zig.callR (Zig.vindex i45.lanes (25 : BitVec 64))
      let i73 ← Zig.callR (Zig.vindex i45.lanes (26 : BitVec 64))
      let i74 ← Zig.callR (Zig.vindex i45.lanes (27 : BitVec 64))
      let i75 ← Zig.callR (Zig.vindex i45.lanes (28 : BitVec 64))
      let i76 ← Zig.callR (Zig.vindex i45.lanes (29 : BitVec 64))
      let i77 ← Zig.callR (Zig.vindex i45.lanes (30 : BitVec 64))
      let i78 ← Zig.callR (Zig.vindex i45.lanes (31 : BitVec 64))
      let i79 ← Zig.callR (Zig.vindex i45.lanes (32 : BitVec 64))
      let i80 ← Zig.callR (Zig.vindex i45.lanes (33 : BitVec 64))
      let i81 ← Zig.callR (Zig.vindex i45.lanes (34 : BitVec 64))
      let i82 ← Zig.callR (Zig.vindex i45.lanes (35 : BitVec 64))
      let i83 ← Zig.callR (Zig.vindex i45.lanes (36 : BitVec 64))
      let i84 ← Zig.callR (Zig.vindex i45.lanes (37 : BitVec 64))
      let i85 ← Zig.callR (Zig.vindex i45.lanes (38 : BitVec 64))
      let i86 ← Zig.callR (Zig.vindex i45.lanes (39 : BitVec 64))
      let i87 ← Zig.callR (Zig.vindex i45.lanes (40 : BitVec 64))
      let i88 ← Zig.callR (Zig.vindex i45.lanes (41 : BitVec 64))
      let i89 ← Zig.callR (Zig.vindex i45.lanes (42 : BitVec 64))
      let i90 ← Zig.callR (Zig.vindex i45.lanes (43 : BitVec 64))
      let i91 ← Zig.callR (Zig.vindex i45.lanes (44 : BitVec 64))
      let i92 ← Zig.callR (Zig.vindex i45.lanes (45 : BitVec 64))
      let i93 ← Zig.callR (Zig.vindex i45.lanes (46 : BitVec 64))
      let i94 ← Zig.callR (Zig.vindex i45.lanes (47 : BitVec 64))
      let i95 ← Zig.callR (Zig.vindex i45.lanes (48 : BitVec 64))
      let i96 ← Zig.callR (Zig.vindex i45.lanes (49 : BitVec 64))
      let i97 ← Zig.callR (Zig.vindex i45.lanes (50 : BitVec 64))
      let i98 ← Zig.callR (Zig.vindex i45.lanes (51 : BitVec 64))
      let i99 ← Zig.callR (Zig.vindex i45.lanes (52 : BitVec 64))
      let i100 ← Zig.callR (Zig.vindex i45.lanes (53 : BitVec 64))
      let i101 ← Zig.callR (Zig.vindex i45.lanes (54 : BitVec 64))
      let i102 ← Zig.callR (Zig.vindex i45.lanes (55 : BitVec 64))
      let i103 ← Zig.callR (Zig.vindex i45.lanes (56 : BitVec 64))
      let i104 ← Zig.callR (Zig.vindex i45.lanes (57 : BitVec 64))
      let i105 ← Zig.callR (Zig.vindex i45.lanes (58 : BitVec 64))
      let i106 ← Zig.callR (Zig.vindex i45.lanes (59 : BitVec 64))
      let i107 ← Zig.callR (Zig.vindex i45.lanes (60 : BitVec 64))
      let i108 ← Zig.callR (Zig.vindex i45.lanes (61 : BitVec 64))
      let i109 ← Zig.callR (Zig.vindex i45.lanes (62 : BitVec 64))
      let i110 ← Zig.callR (Zig.vindex i45.lanes (63 : BitVec 64))
      let i111 ← Zig.callR (Zig.vindex i45.lanes (64 : BitVec 64))
      let i112 ← pure ((set_option maxRecDepth 1032 in #v[i47, i48, i49, i50, i51, i52, i53, i54, i55, i56, i57, i58, i59, i60, i61, i62, i63, i64, i65, i66, i67, i68, i69, i70, i71, i72, i73, i74, i75, i76, i77, i78, i79, i80, i81, i82, i83, i84, i85, i86, i87, i88, i89, i90, i91, i92, i93, i94, i95, i96, i97, i98, i99, i100, i101, i102, i103, i104, i105, i106, i107, i108, i109, i110, i111]) : Vector (Bool) 65)
      let _i113 ← (letI : Zig.Enc (Vector (Bool) 65) := Zig.Enc.vectorWith 65 (Zig.boolEncLoose); Zig.store (α := Vector (Bool) 65) 1 i46 i112)
      let _i115 ← modify (fun s => { s with h := (0 : BitVec 64) })
      let _i117 ← modify (fun s => { s with local116 := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (fromInt__anon_33b535f5b1a3.loop119 i46) fromInt__anon_33b535f5b1a3.again119) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit) with
      | .br118 => (do
        let i140 ← pure ((← get).h)
        pure (.ret i140))
      | e => pure e)
    | e => pure e) : Zig.MM fromInt__anon_33b535f5b1a3Locals fromInt__anon_33b535f5b1a3Exit).run' { (default : fromInt__anon_33b535f5b1a3Locals) with lanes := s46 }
  Zig.free s46
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fromInt__anon_33b535f5b1a3.loop119 fromInt__anon_33b535f5b1a3.loop7 fromInt__anon_33b535f5b1a3

structure fromInt65Locals where
  deriving Inhabited

inductive fromInt65Exit where
  | ret (v : BitVec 64)

def fromInt65 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (fromInt__anon_33b535f5b1a3 p0 p1)
    pure (.ret i2)) : Zig.MM fromInt65Locals fromInt65Exit).run' (default : fromInt65Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] fromInt65

structure pattern__anon_3fe4edfb7c78Locals where
  lanes : Zig.Ptr
  local4 : BitVec 64
  deriving Inhabited

inductive pattern__anon_3fe4edfb7c78Exit where
  | ret (v : Vector (Bool) 129)
  | br14 (v : BitVec 64)
  | br9
  | br6
  | rep7

def pattern__anon_3fe4edfb7c78.again7 : pattern__anon_3fe4edfb7c78Exit → Bool
  | .rep7 => true
  | _ => false

def pattern__anon_3fe4edfb7c78.loop7 (p0 : BitVec 64) (p1 : BitVec 64) (i2 : Zig.Ptr) : Zig.MM pattern__anon_3fe4edfb7c78Locals pattern__anon_3fe4edfb7c78Exit := do
  Zig.callM Zig.tick
  let i8 ← pure ((← get).local4)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i10 (129 : BitVec 64))
    if i11 then (do
      let i13 ← Zig.callM (Zig.checkIndex (129 : BitVec 64) i8) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 1 i8))
      match ← ((do
        let i15 ← Zig.divTrunc false i8 (64 : BitVec 64)
        let i16 ← Zig.rem false i15 (2 : BitVec 64)
        let i17 ← pure (i16)
        let i18 ← pure (i17 == (0 : BitVec 64))
        if i18 then (do
          pure (.br14 p0))
        else (do
          pure (.br14 p1))) : Zig.MM pattern__anon_3fe4edfb7c78Locals pattern__anon_3fe4edfb7c78Exit) with
      | .br14 v14 => (do
        let i22 ← Zig.mul false (37 : BitVec 64) i8
        let i23 ← Zig.rem false i22 (64 : BitVec 64)
        let i24 ← Zig.intCast false false 6 i23
        let i25 ← pure (Zig.shr false v14 i24)
        let i26 ← pure (i25 &&& (1 : BitVec 64))
        let i27 ← pure (i26 == (1 : BitVec 64))
        let i28 ← Zig.rem false i8 (5 : BitVec 64)
        let i29 ← pure (i28)
        let i30 ← pure (i29 == (0 : BitVec 64))
        let i31 ← pure (i27 != i30)
        let _i32 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i13 i31)
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM pattern__anon_3fe4edfb7c78Locals pattern__anon_3fe4edfb7c78Exit) with
  | .br9 => (do
    let i35 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i36 ← modify (fun s => { s with local4 := i35 })
    pure .rep7)
  | e => pure e

def pattern__anon_3fe4edfb7c78 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (Vector (Bool) 129) := do
  let s2 ← Zig.allocStack 129 1
  let e ← ((do
    let i2 ← pure (← get).lanes
    let _i3 ← (letI : Zig.Enc (Vector (Bool) 129) := Zig.Enc.vectorWith 129 (Zig.boolEncLoose); Zig.storeUndef (Vector (Bool) 129) 1 i2)
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (pattern__anon_3fe4edfb7c78.loop7 p0 p1 i2) pattern__anon_3fe4edfb7c78.again7) : Zig.MM pattern__anon_3fe4edfb7c78Locals pattern__anon_3fe4edfb7c78Exit) with
    | .br6 => (do
      let i38 ← (letI : Zig.Enc (Vector (Bool) 129) := Zig.Enc.vectorWith 129 (Zig.boolEncLoose); Zig.load (Vector (Bool) 129) 1 i2)
      pure (.ret i38))
    | e => pure e) : Zig.MM pattern__anon_3fe4edfb7c78Locals pattern__anon_3fe4edfb7c78Exit).run' { (default : pattern__anon_3fe4edfb7c78Locals) with lanes := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] pattern__anon_3fe4edfb7c78.loop7 pattern__anon_3fe4edfb7c78

structure pattern__anon_ba309b93d3caLocals where
  lanes : Zig.Ptr
  local4 : BitVec 64
  deriving Inhabited

inductive pattern__anon_ba309b93d3caExit where
  | ret (v : Vector (Bool) 257)
  | br14 (v : BitVec 64)
  | br9
  | br6
  | rep7

def pattern__anon_ba309b93d3ca.again7 : pattern__anon_ba309b93d3caExit → Bool
  | .rep7 => true
  | _ => false

def pattern__anon_ba309b93d3ca.loop7 (p0 : BitVec 64) (p1 : BitVec 64) (i2 : Zig.Ptr) : Zig.MM pattern__anon_ba309b93d3caLocals pattern__anon_ba309b93d3caExit := do
  Zig.callM Zig.tick
  let i8 ← pure ((← get).local4)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i10 (257 : BitVec 64))
    if i11 then (do
      let i13 ← Zig.callM (Zig.checkIndex (257 : BitVec 64) i8) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 1 i8))
      match ← ((do
        let i15 ← Zig.divTrunc false i8 (64 : BitVec 64)
        let i16 ← Zig.rem false i15 (2 : BitVec 64)
        let i17 ← pure (i16)
        let i18 ← pure (i17 == (0 : BitVec 64))
        if i18 then (do
          pure (.br14 p0))
        else (do
          pure (.br14 p1))) : Zig.MM pattern__anon_ba309b93d3caLocals pattern__anon_ba309b93d3caExit) with
      | .br14 v14 => (do
        let i22 ← Zig.mul false (37 : BitVec 64) i8
        let i23 ← Zig.rem false i22 (64 : BitVec 64)
        let i24 ← Zig.intCast false false 6 i23
        let i25 ← pure (Zig.shr false v14 i24)
        let i26 ← pure (i25 &&& (1 : BitVec 64))
        let i27 ← pure (i26 == (1 : BitVec 64))
        let i28 ← Zig.rem false i8 (5 : BitVec 64)
        let i29 ← pure (i28)
        let i30 ← pure (i29 == (0 : BitVec 64))
        let i31 ← pure (i27 != i30)
        let _i32 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i13 i31)
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM pattern__anon_ba309b93d3caLocals pattern__anon_ba309b93d3caExit) with
  | .br9 => (do
    let i35 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i36 ← modify (fun s => { s with local4 := i35 })
    pure .rep7)
  | e => pure e

def pattern__anon_ba309b93d3ca (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (Vector (Bool) 257) := do
  let s2 ← Zig.allocStack 257 1
  let e ← ((do
    let i2 ← pure (← get).lanes
    let _i3 ← (letI : Zig.Enc (Vector (Bool) 257) := Zig.Enc.vectorWith 257 (Zig.boolEncLoose); Zig.storeUndef (Vector (Bool) 257) 1 i2)
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (pattern__anon_ba309b93d3ca.loop7 p0 p1 i2) pattern__anon_ba309b93d3ca.again7) : Zig.MM pattern__anon_ba309b93d3caLocals pattern__anon_ba309b93d3caExit) with
    | .br6 => (do
      let i38 ← (letI : Zig.Enc (Vector (Bool) 257) := Zig.Enc.vectorWith 257 (Zig.boolEncLoose); Zig.load (Vector (Bool) 257) 1 i2)
      pure (.ret i38))
    | e => pure e) : Zig.MM pattern__anon_ba309b93d3caLocals pattern__anon_ba309b93d3caExit).run' { (default : pattern__anon_ba309b93d3caLocals) with lanes := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] pattern__anon_ba309b93d3ca.loop7 pattern__anon_ba309b93d3ca

structure pattern__anon_c775f66b0a2fLocals where
  lanes : Zig.Ptr
  local4 : BitVec 64
  deriving Inhabited

inductive pattern__anon_c775f66b0a2fExit where
  | ret (v : Vector (Bool) 65)
  | br14 (v : BitVec 64)
  | br9
  | br6
  | rep7

def pattern__anon_c775f66b0a2f.again7 : pattern__anon_c775f66b0a2fExit → Bool
  | .rep7 => true
  | _ => false

def pattern__anon_c775f66b0a2f.loop7 (p0 : BitVec 64) (p1 : BitVec 64) (i2 : Zig.Ptr) : Zig.MM pattern__anon_c775f66b0a2fLocals pattern__anon_c775f66b0a2fExit := do
  Zig.callM Zig.tick
  let i8 ← pure ((← get).local4)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i10 (65 : BitVec 64))
    if i11 then (do
      let i13 ← Zig.callM (Zig.checkIndex (65 : BitVec 64) i8) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 1 i8))
      match ← ((do
        let i15 ← Zig.divTrunc false i8 (64 : BitVec 64)
        let i16 ← Zig.rem false i15 (2 : BitVec 64)
        let i17 ← pure (i16)
        let i18 ← pure (i17 == (0 : BitVec 64))
        if i18 then (do
          pure (.br14 p0))
        else (do
          pure (.br14 p1))) : Zig.MM pattern__anon_c775f66b0a2fLocals pattern__anon_c775f66b0a2fExit) with
      | .br14 v14 => (do
        let i22 ← Zig.mul false (37 : BitVec 64) i8
        let i23 ← Zig.rem false i22 (64 : BitVec 64)
        let i24 ← Zig.intCast false false 6 i23
        let i25 ← pure (Zig.shr false v14 i24)
        let i26 ← pure (i25 &&& (1 : BitVec 64))
        let i27 ← pure (i26 == (1 : BitVec 64))
        let i28 ← Zig.rem false i8 (5 : BitVec 64)
        let i29 ← pure (i28)
        let i30 ← pure (i29 == (0 : BitVec 64))
        let i31 ← pure (i27 != i30)
        let _i32 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i13 i31)
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM pattern__anon_c775f66b0a2fLocals pattern__anon_c775f66b0a2fExit) with
  | .br9 => (do
    let i35 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i36 ← modify (fun s => { s with local4 := i35 })
    pure .rep7)
  | e => pure e

def pattern__anon_c775f66b0a2f (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (Vector (Bool) 65) := do
  let s2 ← Zig.allocStack 65 1
  let e ← ((do
    let i2 ← pure (← get).lanes
    let _i3 ← (letI : Zig.Enc (Vector (Bool) 65) := Zig.Enc.vectorWith 65 (Zig.boolEncLoose); Zig.storeUndef (Vector (Bool) 65) 1 i2)
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (pattern__anon_c775f66b0a2f.loop7 p0 p1 i2) pattern__anon_c775f66b0a2f.again7) : Zig.MM pattern__anon_c775f66b0a2fLocals pattern__anon_c775f66b0a2fExit) with
    | .br6 => (do
      let i38 ← (letI : Zig.Enc (Vector (Bool) 65) := Zig.Enc.vectorWith 65 (Zig.boolEncLoose); Zig.load (Vector (Bool) 65) 1 i2)
      pure (.ret i38))
    | e => pure e) : Zig.MM pattern__anon_c775f66b0a2fLocals pattern__anon_c775f66b0a2fExit).run' { (default : pattern__anon_c775f66b0a2fLocals) with lanes := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] pattern__anon_c775f66b0a2f.loop7 pattern__anon_c775f66b0a2f

structure toInt__anon_41b8c4e2272eLocals where
  h : BitVec 64
  local136 : BitVec 64
  deriving Inhabited

inductive toInt__anon_41b8c4e2272eExit where
  | ret (v : BitVec 64)
  | br149
  | br145
  | br141
  | br138
  | rep139

def toInt__anon_41b8c4e2272e.again139 : toInt__anon_41b8c4e2272eExit → Bool
  | .rep139 => true
  | _ => false

def toInt__anon_41b8c4e2272e.loop139 (i133 : BitVec 129) : Zig.MM toInt__anon_41b8c4e2272eLocals toInt__anon_41b8c4e2272eExit := do
  Zig.callM Zig.tick
  let i140 ← pure ((← get).local136)
  match ← ((do
    let i142 ← pure (i140)
    let i143 ← pure (Zig.lt false i142 (129 : BitVec 64))
    if i143 then (do
      match ← ((do
        let i146 ← Zig.intCast false false 8 i140
        let i147 ← pure (Zig.shr false i133 i146)
        let i148 ← pure (Zig.lt false i146 (129 : BitVec 8))
        match ← ((do
          if i148 then (do
            pure .br149)
          else (do
            throw (.site toInt__anon_41b8c4e2272eLocals 152 .overflow))) : Zig.MM toInt__anon_41b8c4e2272eLocals toInt__anon_41b8c4e2272eExit) with
        | .br149 => (do
          let i154 ← pure (i147 &&& (1 : BitVec 129))
          let i155 ← pure (i154 == (1 : BitVec 129))
          if i155 then (do
            let i157 ← pure ((← get).h)
            let i158 ← Zig.callR (weight i140)
            let i159 ← pure (Zig.addWrap i157 i158)
            let _i160 ← modify (fun s => { s with h := i159 })
            pure .br145)
          else (do
            pure .br145))
        | e => pure e) : Zig.MM toInt__anon_41b8c4e2272eLocals toInt__anon_41b8c4e2272eExit) with
      | .br145 => (do
        pure .br141)
      | e => pure e)
    else (do
      pure .br138)) : Zig.MM toInt__anon_41b8c4e2272eLocals toInt__anon_41b8c4e2272eExit) with
  | .br141 => (do
    let i165 ← Zig.add false i140 (1 : BitVec 64) (safe := false)
    let _i166 ← modify (fun s => { s with local136 := i165 })
    pure .rep139)
  | e => pure e

def toInt__anon_41b8c4e2272e.part42 (i2 : Vector (Bool) 129) (i3 : Bool) (i4 : Bool) (i5 : Bool) (i6 : Bool) (i7 : Bool) (i8 : Bool) (i9 : Bool) (i10 : Bool) (i11 : Bool) (i12 : Bool) (i13 : Bool) (i14 : Bool) (i15 : Bool) (i16 : Bool) (i17 : Bool) (i18 : Bool) (i19 : Bool) (i20 : Bool) (i21 : Bool) (i22 : Bool) (i23 : Bool) (i24 : Bool) (i25 : Bool) (i26 : Bool) (i27 : Bool) (i28 : Bool) (i29 : Bool) (i30 : Bool) (i31 : Bool) (i32 : Bool) (i33 : Bool) (i34 : Bool) (i35 : Bool) (i36 : Bool) (i37 : Bool) (i38 : Bool) (i39 : Bool) (i40 : Bool) (i41 : Bool) : Zig.MM toInt__anon_41b8c4e2272eLocals toInt__anon_41b8c4e2272eExit := do
  let i42 ← Zig.callR (Zig.vindex i2 (39 : BitVec 64))
  let i43 ← Zig.callR (Zig.vindex i2 (40 : BitVec 64))
  let i44 ← Zig.callR (Zig.vindex i2 (41 : BitVec 64))
  let i45 ← Zig.callR (Zig.vindex i2 (42 : BitVec 64))
  let i46 ← Zig.callR (Zig.vindex i2 (43 : BitVec 64))
  let i47 ← Zig.callR (Zig.vindex i2 (44 : BitVec 64))
  let i48 ← Zig.callR (Zig.vindex i2 (45 : BitVec 64))
  let i49 ← Zig.callR (Zig.vindex i2 (46 : BitVec 64))
  let i50 ← Zig.callR (Zig.vindex i2 (47 : BitVec 64))
  let i51 ← Zig.callR (Zig.vindex i2 (48 : BitVec 64))
  let i52 ← Zig.callR (Zig.vindex i2 (49 : BitVec 64))
  let i53 ← Zig.callR (Zig.vindex i2 (50 : BitVec 64))
  let i54 ← Zig.callR (Zig.vindex i2 (51 : BitVec 64))
  let i55 ← Zig.callR (Zig.vindex i2 (52 : BitVec 64))
  let i56 ← Zig.callR (Zig.vindex i2 (53 : BitVec 64))
  let i57 ← Zig.callR (Zig.vindex i2 (54 : BitVec 64))
  let i58 ← Zig.callR (Zig.vindex i2 (55 : BitVec 64))
  let i59 ← Zig.callR (Zig.vindex i2 (56 : BitVec 64))
  let i60 ← Zig.callR (Zig.vindex i2 (57 : BitVec 64))
  let i61 ← Zig.callR (Zig.vindex i2 (58 : BitVec 64))
  let i62 ← Zig.callR (Zig.vindex i2 (59 : BitVec 64))
  let i63 ← Zig.callR (Zig.vindex i2 (60 : BitVec 64))
  let i64 ← Zig.callR (Zig.vindex i2 (61 : BitVec 64))
  let i65 ← Zig.callR (Zig.vindex i2 (62 : BitVec 64))
  let i66 ← Zig.callR (Zig.vindex i2 (63 : BitVec 64))
  let i67 ← Zig.callR (Zig.vindex i2 (64 : BitVec 64))
  let i68 ← Zig.callR (Zig.vindex i2 (65 : BitVec 64))
  let i69 ← Zig.callR (Zig.vindex i2 (66 : BitVec 64))
  let i70 ← Zig.callR (Zig.vindex i2 (67 : BitVec 64))
  let i71 ← Zig.callR (Zig.vindex i2 (68 : BitVec 64))
  let i72 ← Zig.callR (Zig.vindex i2 (69 : BitVec 64))
  let i73 ← Zig.callR (Zig.vindex i2 (70 : BitVec 64))
  let i74 ← Zig.callR (Zig.vindex i2 (71 : BitVec 64))
  let i75 ← Zig.callR (Zig.vindex i2 (72 : BitVec 64))
  let i76 ← Zig.callR (Zig.vindex i2 (73 : BitVec 64))
  let i77 ← Zig.callR (Zig.vindex i2 (74 : BitVec 64))
  let i78 ← Zig.callR (Zig.vindex i2 (75 : BitVec 64))
  let i79 ← Zig.callR (Zig.vindex i2 (76 : BitVec 64))
  let i80 ← Zig.callR (Zig.vindex i2 (77 : BitVec 64))
  let i81 ← Zig.callR (Zig.vindex i2 (78 : BitVec 64))
  let i82 ← Zig.callR (Zig.vindex i2 (79 : BitVec 64))
  let i83 ← Zig.callR (Zig.vindex i2 (80 : BitVec 64))
  let i84 ← Zig.callR (Zig.vindex i2 (81 : BitVec 64))
  let i85 ← Zig.callR (Zig.vindex i2 (82 : BitVec 64))
  let i86 ← Zig.callR (Zig.vindex i2 (83 : BitVec 64))
  let i87 ← Zig.callR (Zig.vindex i2 (84 : BitVec 64))
  let i88 ← Zig.callR (Zig.vindex i2 (85 : BitVec 64))
  let i89 ← Zig.callR (Zig.vindex i2 (86 : BitVec 64))
  let i90 ← Zig.callR (Zig.vindex i2 (87 : BitVec 64))
  let i91 ← Zig.callR (Zig.vindex i2 (88 : BitVec 64))
  let i92 ← Zig.callR (Zig.vindex i2 (89 : BitVec 64))
  let i93 ← Zig.callR (Zig.vindex i2 (90 : BitVec 64))
  let i94 ← Zig.callR (Zig.vindex i2 (91 : BitVec 64))
  let i95 ← Zig.callR (Zig.vindex i2 (92 : BitVec 64))
  let i96 ← Zig.callR (Zig.vindex i2 (93 : BitVec 64))
  let i97 ← Zig.callR (Zig.vindex i2 (94 : BitVec 64))
  let i98 ← Zig.callR (Zig.vindex i2 (95 : BitVec 64))
  let i99 ← Zig.callR (Zig.vindex i2 (96 : BitVec 64))
  let i100 ← Zig.callR (Zig.vindex i2 (97 : BitVec 64))
  let i101 ← Zig.callR (Zig.vindex i2 (98 : BitVec 64))
  let i102 ← Zig.callR (Zig.vindex i2 (99 : BitVec 64))
  let i103 ← Zig.callR (Zig.vindex i2 (100 : BitVec 64))
  let i104 ← Zig.callR (Zig.vindex i2 (101 : BitVec 64))
  let i105 ← Zig.callR (Zig.vindex i2 (102 : BitVec 64))
  let i106 ← Zig.callR (Zig.vindex i2 (103 : BitVec 64))
  let i107 ← Zig.callR (Zig.vindex i2 (104 : BitVec 64))
  let i108 ← Zig.callR (Zig.vindex i2 (105 : BitVec 64))
  let i109 ← Zig.callR (Zig.vindex i2 (106 : BitVec 64))
  let i110 ← Zig.callR (Zig.vindex i2 (107 : BitVec 64))
  let i111 ← Zig.callR (Zig.vindex i2 (108 : BitVec 64))
  let i112 ← Zig.callR (Zig.vindex i2 (109 : BitVec 64))
  let i113 ← Zig.callR (Zig.vindex i2 (110 : BitVec 64))
  let i114 ← Zig.callR (Zig.vindex i2 (111 : BitVec 64))
  let i115 ← Zig.callR (Zig.vindex i2 (112 : BitVec 64))
  let i116 ← Zig.callR (Zig.vindex i2 (113 : BitVec 64))
  let i117 ← Zig.callR (Zig.vindex i2 (114 : BitVec 64))
  let i118 ← Zig.callR (Zig.vindex i2 (115 : BitVec 64))
  let i119 ← Zig.callR (Zig.vindex i2 (116 : BitVec 64))
  let i120 ← Zig.callR (Zig.vindex i2 (117 : BitVec 64))
  let i121 ← Zig.callR (Zig.vindex i2 (118 : BitVec 64))
  let i122 ← Zig.callR (Zig.vindex i2 (119 : BitVec 64))
  let i123 ← Zig.callR (Zig.vindex i2 (120 : BitVec 64))
  let i124 ← Zig.callR (Zig.vindex i2 (121 : BitVec 64))
  let i125 ← Zig.callR (Zig.vindex i2 (122 : BitVec 64))
  let i126 ← Zig.callR (Zig.vindex i2 (123 : BitVec 64))
  let i127 ← Zig.callR (Zig.vindex i2 (124 : BitVec 64))
  let i128 ← Zig.callR (Zig.vindex i2 (125 : BitVec 64))
  let i129 ← Zig.callR (Zig.vindex i2 (126 : BitVec 64))
  let i130 ← Zig.callR (Zig.vindex i2 (127 : BitVec 64))
  let i131 ← Zig.callR (Zig.vindex i2 (128 : BitVec 64))
  let i132 ← pure ((⟨(set_option maxRecDepth 1544 in #v[i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28, i29, i30, i31, i32, i33, i34, i35, i36, i37, i38, i39, i40, i41, i42, i43, i44, i45, i46, i47, i48, i49, i50, i51, i52, i53, i54, i55, i56, i57, i58, i59, i60, i61, i62, i63, i64, i65, i66, i67, i68, i69, i70, i71, i72, i73, i74, i75, i76, i77, i78, i79, i80, i81, i82, i83, i84, i85, i86, i87, i88, i89, i90, i91, i92, i93, i94, i95, i96, i97, i98, i99, i100, i101, i102, i103, i104, i105, i106, i107, i108, i109, i110, i111, i112, i113, i114, i115, i116, i117, i118, i119, i120, i121, i122, i123, i124, i125, i126, i127, i128, i129, i130, i131])⟩ : Zig.Vec (Bool) 129))
  let i133 ← Zig.reprCast (BitVec 129) (i132 : Zig.Vec (Bool) 129)
  let _i135 ← modify (fun s => { s with h := (0 : BitVec 64) })
  let _i137 ← modify (fun s => { s with local136 := (0 : BitVec 64) })
  match ← ((do
    Zig.loop (toInt__anon_41b8c4e2272e.loop139 i133) toInt__anon_41b8c4e2272e.again139) : Zig.MM toInt__anon_41b8c4e2272eLocals toInt__anon_41b8c4e2272eExit) with
  | .br138 => (do
    let i168 ← pure ((← get).h)
    pure (.ret i168))
  | e => pure e

def toInt__anon_41b8c4e2272e (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (pattern__anon_3fe4edfb7c78 p0 p1)
    let i3 ← Zig.callR (Zig.vindex i2 (0 : BitVec 64))
    let i4 ← Zig.callR (Zig.vindex i2 (1 : BitVec 64))
    let i5 ← Zig.callR (Zig.vindex i2 (2 : BitVec 64))
    let i6 ← Zig.callR (Zig.vindex i2 (3 : BitVec 64))
    let i7 ← Zig.callR (Zig.vindex i2 (4 : BitVec 64))
    let i8 ← Zig.callR (Zig.vindex i2 (5 : BitVec 64))
    let i9 ← Zig.callR (Zig.vindex i2 (6 : BitVec 64))
    let i10 ← Zig.callR (Zig.vindex i2 (7 : BitVec 64))
    let i11 ← Zig.callR (Zig.vindex i2 (8 : BitVec 64))
    let i12 ← Zig.callR (Zig.vindex i2 (9 : BitVec 64))
    let i13 ← Zig.callR (Zig.vindex i2 (10 : BitVec 64))
    let i14 ← Zig.callR (Zig.vindex i2 (11 : BitVec 64))
    let i15 ← Zig.callR (Zig.vindex i2 (12 : BitVec 64))
    let i16 ← Zig.callR (Zig.vindex i2 (13 : BitVec 64))
    let i17 ← Zig.callR (Zig.vindex i2 (14 : BitVec 64))
    let i18 ← Zig.callR (Zig.vindex i2 (15 : BitVec 64))
    let i19 ← Zig.callR (Zig.vindex i2 (16 : BitVec 64))
    let i20 ← Zig.callR (Zig.vindex i2 (17 : BitVec 64))
    let i21 ← Zig.callR (Zig.vindex i2 (18 : BitVec 64))
    let i22 ← Zig.callR (Zig.vindex i2 (19 : BitVec 64))
    let i23 ← Zig.callR (Zig.vindex i2 (20 : BitVec 64))
    let i24 ← Zig.callR (Zig.vindex i2 (21 : BitVec 64))
    let i25 ← Zig.callR (Zig.vindex i2 (22 : BitVec 64))
    let i26 ← Zig.callR (Zig.vindex i2 (23 : BitVec 64))
    let i27 ← Zig.callR (Zig.vindex i2 (24 : BitVec 64))
    let i28 ← Zig.callR (Zig.vindex i2 (25 : BitVec 64))
    let i29 ← Zig.callR (Zig.vindex i2 (26 : BitVec 64))
    let i30 ← Zig.callR (Zig.vindex i2 (27 : BitVec 64))
    let i31 ← Zig.callR (Zig.vindex i2 (28 : BitVec 64))
    let i32 ← Zig.callR (Zig.vindex i2 (29 : BitVec 64))
    let i33 ← Zig.callR (Zig.vindex i2 (30 : BitVec 64))
    let i34 ← Zig.callR (Zig.vindex i2 (31 : BitVec 64))
    let i35 ← Zig.callR (Zig.vindex i2 (32 : BitVec 64))
    let i36 ← Zig.callR (Zig.vindex i2 (33 : BitVec 64))
    let i37 ← Zig.callR (Zig.vindex i2 (34 : BitVec 64))
    let i38 ← Zig.callR (Zig.vindex i2 (35 : BitVec 64))
    let i39 ← Zig.callR (Zig.vindex i2 (36 : BitVec 64))
    let i40 ← Zig.callR (Zig.vindex i2 (37 : BitVec 64))
    let i41 ← Zig.callR (Zig.vindex i2 (38 : BitVec 64))
    toInt__anon_41b8c4e2272e.part42 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41) : Zig.MM toInt__anon_41b8c4e2272eLocals toInt__anon_41b8c4e2272eExit).run' (default : toInt__anon_41b8c4e2272eLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] toInt__anon_41b8c4e2272e.loop139 toInt__anon_41b8c4e2272e.part42 toInt__anon_41b8c4e2272e

structure toInt129Locals where
  deriving Inhabited

inductive toInt129Exit where
  | ret (v : BitVec 64)

def toInt129 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (toInt__anon_41b8c4e2272e p0 p1)
    pure (.ret i2)) : Zig.MM toInt129Locals toInt129Exit).run' (default : toInt129Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] toInt129

structure toInt__anon_5feac96144d7Locals where
  h : BitVec 64
  local264 : BitVec 64
  deriving Inhabited

inductive toInt__anon_5feac96144d7Exit where
  | ret (v : BitVec 64)
  | br277
  | br273
  | br269
  | br266
  | rep267

def toInt__anon_5feac96144d7.again267 : toInt__anon_5feac96144d7Exit → Bool
  | .rep267 => true
  | _ => false

def toInt__anon_5feac96144d7.loop267 (i261 : BitVec 257) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit := do
  Zig.callM Zig.tick
  let i268 ← pure ((← get).local264)
  match ← ((do
    let i270 ← pure (i268)
    let i271 ← pure (Zig.lt false i270 (257 : BitVec 64))
    if i271 then (do
      match ← ((do
        let i274 ← Zig.intCast false false 9 i268
        let i275 ← pure (Zig.shr false i261 i274)
        let i276 ← pure (Zig.lt false i274 (257 : BitVec 9))
        match ← ((do
          if i276 then (do
            pure .br277)
          else (do
            throw (.site toInt__anon_5feac96144d7Locals 280 .overflow))) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit) with
        | .br277 => (do
          let i282 ← pure (i275 &&& (1 : BitVec 257))
          let i283 ← pure (i282 == (1 : BitVec 257))
          if i283 then (do
            let i285 ← pure ((← get).h)
            let i286 ← Zig.callR (weight i268)
            let i287 ← pure (Zig.addWrap i285 i286)
            let _i288 ← modify (fun s => { s with h := i287 })
            pure .br273)
          else (do
            pure .br273))
        | e => pure e) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit) with
      | .br273 => (do
        pure .br269)
      | e => pure e)
    else (do
      pure .br266)) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit) with
  | .br269 => (do
    let i293 ← Zig.add false i268 (1 : BitVec 64) (safe := false)
    let _i294 ← modify (fun s => { s with local264 := i293 })
    pure .rep267)
  | e => pure e

def toInt__anon_5feac96144d7.part170 (i2 : Vector (Bool) 257) (i3 : Bool) (i4 : Bool) (i5 : Bool) (i6 : Bool) (i7 : Bool) (i8 : Bool) (i9 : Bool) (i10 : Bool) (i11 : Bool) (i12 : Bool) (i13 : Bool) (i14 : Bool) (i15 : Bool) (i16 : Bool) (i17 : Bool) (i18 : Bool) (i19 : Bool) (i20 : Bool) (i21 : Bool) (i22 : Bool) (i23 : Bool) (i24 : Bool) (i25 : Bool) (i26 : Bool) (i27 : Bool) (i28 : Bool) (i29 : Bool) (i30 : Bool) (i31 : Bool) (i32 : Bool) (i33 : Bool) (i34 : Bool) (i35 : Bool) (i36 : Bool) (i37 : Bool) (i38 : Bool) (i39 : Bool) (i40 : Bool) (i41 : Bool) (i42 : Bool) (i43 : Bool) (i44 : Bool) (i45 : Bool) (i46 : Bool) (i47 : Bool) (i48 : Bool) (i49 : Bool) (i50 : Bool) (i51 : Bool) (i52 : Bool) (i53 : Bool) (i54 : Bool) (i55 : Bool) (i56 : Bool) (i57 : Bool) (i58 : Bool) (i59 : Bool) (i60 : Bool) (i61 : Bool) (i62 : Bool) (i63 : Bool) (i64 : Bool) (i65 : Bool) (i66 : Bool) (i67 : Bool) (i68 : Bool) (i69 : Bool) (i70 : Bool) (i71 : Bool) (i72 : Bool) (i73 : Bool) (i74 : Bool) (i75 : Bool) (i76 : Bool) (i77 : Bool) (i78 : Bool) (i79 : Bool) (i80 : Bool) (i81 : Bool) (i82 : Bool) (i83 : Bool) (i84 : Bool) (i85 : Bool) (i86 : Bool) (i87 : Bool) (i88 : Bool) (i89 : Bool) (i90 : Bool) (i91 : Bool) (i92 : Bool) (i93 : Bool) (i94 : Bool) (i95 : Bool) (i96 : Bool) (i97 : Bool) (i98 : Bool) (i99 : Bool) (i100 : Bool) (i101 : Bool) (i102 : Bool) (i103 : Bool) (i104 : Bool) (i105 : Bool) (i106 : Bool) (i107 : Bool) (i108 : Bool) (i109 : Bool) (i110 : Bool) (i111 : Bool) (i112 : Bool) (i113 : Bool) (i114 : Bool) (i115 : Bool) (i116 : Bool) (i117 : Bool) (i118 : Bool) (i119 : Bool) (i120 : Bool) (i121 : Bool) (i122 : Bool) (i123 : Bool) (i124 : Bool) (i125 : Bool) (i126 : Bool) (i127 : Bool) (i128 : Bool) (i129 : Bool) (i130 : Bool) (i131 : Bool) (i132 : Bool) (i133 : Bool) (i134 : Bool) (i135 : Bool) (i136 : Bool) (i137 : Bool) (i138 : Bool) (i139 : Bool) (i140 : Bool) (i141 : Bool) (i142 : Bool) (i143 : Bool) (i144 : Bool) (i145 : Bool) (i146 : Bool) (i147 : Bool) (i148 : Bool) (i149 : Bool) (i150 : Bool) (i151 : Bool) (i152 : Bool) (i153 : Bool) (i154 : Bool) (i155 : Bool) (i156 : Bool) (i157 : Bool) (i158 : Bool) (i159 : Bool) (i160 : Bool) (i161 : Bool) (i162 : Bool) (i163 : Bool) (i164 : Bool) (i165 : Bool) (i166 : Bool) (i167 : Bool) (i168 : Bool) (i169 : Bool) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit := do
  let i170 ← Zig.callR (Zig.vindex i2 (167 : BitVec 64))
  let i171 ← Zig.callR (Zig.vindex i2 (168 : BitVec 64))
  let i172 ← Zig.callR (Zig.vindex i2 (169 : BitVec 64))
  let i173 ← Zig.callR (Zig.vindex i2 (170 : BitVec 64))
  let i174 ← Zig.callR (Zig.vindex i2 (171 : BitVec 64))
  let i175 ← Zig.callR (Zig.vindex i2 (172 : BitVec 64))
  let i176 ← Zig.callR (Zig.vindex i2 (173 : BitVec 64))
  let i177 ← Zig.callR (Zig.vindex i2 (174 : BitVec 64))
  let i178 ← Zig.callR (Zig.vindex i2 (175 : BitVec 64))
  let i179 ← Zig.callR (Zig.vindex i2 (176 : BitVec 64))
  let i180 ← Zig.callR (Zig.vindex i2 (177 : BitVec 64))
  let i181 ← Zig.callR (Zig.vindex i2 (178 : BitVec 64))
  let i182 ← Zig.callR (Zig.vindex i2 (179 : BitVec 64))
  let i183 ← Zig.callR (Zig.vindex i2 (180 : BitVec 64))
  let i184 ← Zig.callR (Zig.vindex i2 (181 : BitVec 64))
  let i185 ← Zig.callR (Zig.vindex i2 (182 : BitVec 64))
  let i186 ← Zig.callR (Zig.vindex i2 (183 : BitVec 64))
  let i187 ← Zig.callR (Zig.vindex i2 (184 : BitVec 64))
  let i188 ← Zig.callR (Zig.vindex i2 (185 : BitVec 64))
  let i189 ← Zig.callR (Zig.vindex i2 (186 : BitVec 64))
  let i190 ← Zig.callR (Zig.vindex i2 (187 : BitVec 64))
  let i191 ← Zig.callR (Zig.vindex i2 (188 : BitVec 64))
  let i192 ← Zig.callR (Zig.vindex i2 (189 : BitVec 64))
  let i193 ← Zig.callR (Zig.vindex i2 (190 : BitVec 64))
  let i194 ← Zig.callR (Zig.vindex i2 (191 : BitVec 64))
  let i195 ← Zig.callR (Zig.vindex i2 (192 : BitVec 64))
  let i196 ← Zig.callR (Zig.vindex i2 (193 : BitVec 64))
  let i197 ← Zig.callR (Zig.vindex i2 (194 : BitVec 64))
  let i198 ← Zig.callR (Zig.vindex i2 (195 : BitVec 64))
  let i199 ← Zig.callR (Zig.vindex i2 (196 : BitVec 64))
  let i200 ← Zig.callR (Zig.vindex i2 (197 : BitVec 64))
  let i201 ← Zig.callR (Zig.vindex i2 (198 : BitVec 64))
  let i202 ← Zig.callR (Zig.vindex i2 (199 : BitVec 64))
  let i203 ← Zig.callR (Zig.vindex i2 (200 : BitVec 64))
  let i204 ← Zig.callR (Zig.vindex i2 (201 : BitVec 64))
  let i205 ← Zig.callR (Zig.vindex i2 (202 : BitVec 64))
  let i206 ← Zig.callR (Zig.vindex i2 (203 : BitVec 64))
  let i207 ← Zig.callR (Zig.vindex i2 (204 : BitVec 64))
  let i208 ← Zig.callR (Zig.vindex i2 (205 : BitVec 64))
  let i209 ← Zig.callR (Zig.vindex i2 (206 : BitVec 64))
  let i210 ← Zig.callR (Zig.vindex i2 (207 : BitVec 64))
  let i211 ← Zig.callR (Zig.vindex i2 (208 : BitVec 64))
  let i212 ← Zig.callR (Zig.vindex i2 (209 : BitVec 64))
  let i213 ← Zig.callR (Zig.vindex i2 (210 : BitVec 64))
  let i214 ← Zig.callR (Zig.vindex i2 (211 : BitVec 64))
  let i215 ← Zig.callR (Zig.vindex i2 (212 : BitVec 64))
  let i216 ← Zig.callR (Zig.vindex i2 (213 : BitVec 64))
  let i217 ← Zig.callR (Zig.vindex i2 (214 : BitVec 64))
  let i218 ← Zig.callR (Zig.vindex i2 (215 : BitVec 64))
  let i219 ← Zig.callR (Zig.vindex i2 (216 : BitVec 64))
  let i220 ← Zig.callR (Zig.vindex i2 (217 : BitVec 64))
  let i221 ← Zig.callR (Zig.vindex i2 (218 : BitVec 64))
  let i222 ← Zig.callR (Zig.vindex i2 (219 : BitVec 64))
  let i223 ← Zig.callR (Zig.vindex i2 (220 : BitVec 64))
  let i224 ← Zig.callR (Zig.vindex i2 (221 : BitVec 64))
  let i225 ← Zig.callR (Zig.vindex i2 (222 : BitVec 64))
  let i226 ← Zig.callR (Zig.vindex i2 (223 : BitVec 64))
  let i227 ← Zig.callR (Zig.vindex i2 (224 : BitVec 64))
  let i228 ← Zig.callR (Zig.vindex i2 (225 : BitVec 64))
  let i229 ← Zig.callR (Zig.vindex i2 (226 : BitVec 64))
  let i230 ← Zig.callR (Zig.vindex i2 (227 : BitVec 64))
  let i231 ← Zig.callR (Zig.vindex i2 (228 : BitVec 64))
  let i232 ← Zig.callR (Zig.vindex i2 (229 : BitVec 64))
  let i233 ← Zig.callR (Zig.vindex i2 (230 : BitVec 64))
  let i234 ← Zig.callR (Zig.vindex i2 (231 : BitVec 64))
  let i235 ← Zig.callR (Zig.vindex i2 (232 : BitVec 64))
  let i236 ← Zig.callR (Zig.vindex i2 (233 : BitVec 64))
  let i237 ← Zig.callR (Zig.vindex i2 (234 : BitVec 64))
  let i238 ← Zig.callR (Zig.vindex i2 (235 : BitVec 64))
  let i239 ← Zig.callR (Zig.vindex i2 (236 : BitVec 64))
  let i240 ← Zig.callR (Zig.vindex i2 (237 : BitVec 64))
  let i241 ← Zig.callR (Zig.vindex i2 (238 : BitVec 64))
  let i242 ← Zig.callR (Zig.vindex i2 (239 : BitVec 64))
  let i243 ← Zig.callR (Zig.vindex i2 (240 : BitVec 64))
  let i244 ← Zig.callR (Zig.vindex i2 (241 : BitVec 64))
  let i245 ← Zig.callR (Zig.vindex i2 (242 : BitVec 64))
  let i246 ← Zig.callR (Zig.vindex i2 (243 : BitVec 64))
  let i247 ← Zig.callR (Zig.vindex i2 (244 : BitVec 64))
  let i248 ← Zig.callR (Zig.vindex i2 (245 : BitVec 64))
  let i249 ← Zig.callR (Zig.vindex i2 (246 : BitVec 64))
  let i250 ← Zig.callR (Zig.vindex i2 (247 : BitVec 64))
  let i251 ← Zig.callR (Zig.vindex i2 (248 : BitVec 64))
  let i252 ← Zig.callR (Zig.vindex i2 (249 : BitVec 64))
  let i253 ← Zig.callR (Zig.vindex i2 (250 : BitVec 64))
  let i254 ← Zig.callR (Zig.vindex i2 (251 : BitVec 64))
  let i255 ← Zig.callR (Zig.vindex i2 (252 : BitVec 64))
  let i256 ← Zig.callR (Zig.vindex i2 (253 : BitVec 64))
  let i257 ← Zig.callR (Zig.vindex i2 (254 : BitVec 64))
  let i258 ← Zig.callR (Zig.vindex i2 (255 : BitVec 64))
  let i259 ← Zig.callR (Zig.vindex i2 (256 : BitVec 64))
  let i260 ← pure ((⟨(set_option maxRecDepth 2568 in #v[i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28, i29, i30, i31, i32, i33, i34, i35, i36, i37, i38, i39, i40, i41, i42, i43, i44, i45, i46, i47, i48, i49, i50, i51, i52, i53, i54, i55, i56, i57, i58, i59, i60, i61, i62, i63, i64, i65, i66, i67, i68, i69, i70, i71, i72, i73, i74, i75, i76, i77, i78, i79, i80, i81, i82, i83, i84, i85, i86, i87, i88, i89, i90, i91, i92, i93, i94, i95, i96, i97, i98, i99, i100, i101, i102, i103, i104, i105, i106, i107, i108, i109, i110, i111, i112, i113, i114, i115, i116, i117, i118, i119, i120, i121, i122, i123, i124, i125, i126, i127, i128, i129, i130, i131, i132, i133, i134, i135, i136, i137, i138, i139, i140, i141, i142, i143, i144, i145, i146, i147, i148, i149, i150, i151, i152, i153, i154, i155, i156, i157, i158, i159, i160, i161, i162, i163, i164, i165, i166, i167, i168, i169, i170, i171, i172, i173, i174, i175, i176, i177, i178, i179, i180, i181, i182, i183, i184, i185, i186, i187, i188, i189, i190, i191, i192, i193, i194, i195, i196, i197, i198, i199, i200, i201, i202, i203, i204, i205, i206, i207, i208, i209, i210, i211, i212, i213, i214, i215, i216, i217, i218, i219, i220, i221, i222, i223, i224, i225, i226, i227, i228, i229, i230, i231, i232, i233, i234, i235, i236, i237, i238, i239, i240, i241, i242, i243, i244, i245, i246, i247, i248, i249, i250, i251, i252, i253, i254, i255, i256, i257, i258, i259])⟩ : Zig.Vec (Bool) 257))
  let i261 ← Zig.reprCast (BitVec 257) (i260 : Zig.Vec (Bool) 257)
  let _i263 ← modify (fun s => { s with h := (0 : BitVec 64) })
  let _i265 ← modify (fun s => { s with local264 := (0 : BitVec 64) })
  match ← ((do
    Zig.loop (toInt__anon_5feac96144d7.loop267 i261) toInt__anon_5feac96144d7.again267) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit) with
  | .br266 => (do
    let i296 ← pure ((← get).h)
    pure (.ret i296))
  | e => pure e

def toInt__anon_5feac96144d7.part73 (i2 : Vector (Bool) 257) (i3 : Bool) (i4 : Bool) (i5 : Bool) (i6 : Bool) (i7 : Bool) (i8 : Bool) (i9 : Bool) (i10 : Bool) (i11 : Bool) (i12 : Bool) (i13 : Bool) (i14 : Bool) (i15 : Bool) (i16 : Bool) (i17 : Bool) (i18 : Bool) (i19 : Bool) (i20 : Bool) (i21 : Bool) (i22 : Bool) (i23 : Bool) (i24 : Bool) (i25 : Bool) (i26 : Bool) (i27 : Bool) (i28 : Bool) (i29 : Bool) (i30 : Bool) (i31 : Bool) (i32 : Bool) (i33 : Bool) (i34 : Bool) (i35 : Bool) (i36 : Bool) (i37 : Bool) (i38 : Bool) (i39 : Bool) (i40 : Bool) (i41 : Bool) (i42 : Bool) (i43 : Bool) (i44 : Bool) (i45 : Bool) (i46 : Bool) (i47 : Bool) (i48 : Bool) (i49 : Bool) (i50 : Bool) (i51 : Bool) (i52 : Bool) (i53 : Bool) (i54 : Bool) (i55 : Bool) (i56 : Bool) (i57 : Bool) (i58 : Bool) (i59 : Bool) (i60 : Bool) (i61 : Bool) (i62 : Bool) (i63 : Bool) (i64 : Bool) (i65 : Bool) (i66 : Bool) (i67 : Bool) (i68 : Bool) (i69 : Bool) (i70 : Bool) (i71 : Bool) (i72 : Bool) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit := do
  let i73 ← Zig.callR (Zig.vindex i2 (70 : BitVec 64))
  let i74 ← Zig.callR (Zig.vindex i2 (71 : BitVec 64))
  let i75 ← Zig.callR (Zig.vindex i2 (72 : BitVec 64))
  let i76 ← Zig.callR (Zig.vindex i2 (73 : BitVec 64))
  let i77 ← Zig.callR (Zig.vindex i2 (74 : BitVec 64))
  let i78 ← Zig.callR (Zig.vindex i2 (75 : BitVec 64))
  let i79 ← Zig.callR (Zig.vindex i2 (76 : BitVec 64))
  let i80 ← Zig.callR (Zig.vindex i2 (77 : BitVec 64))
  let i81 ← Zig.callR (Zig.vindex i2 (78 : BitVec 64))
  let i82 ← Zig.callR (Zig.vindex i2 (79 : BitVec 64))
  let i83 ← Zig.callR (Zig.vindex i2 (80 : BitVec 64))
  let i84 ← Zig.callR (Zig.vindex i2 (81 : BitVec 64))
  let i85 ← Zig.callR (Zig.vindex i2 (82 : BitVec 64))
  let i86 ← Zig.callR (Zig.vindex i2 (83 : BitVec 64))
  let i87 ← Zig.callR (Zig.vindex i2 (84 : BitVec 64))
  let i88 ← Zig.callR (Zig.vindex i2 (85 : BitVec 64))
  let i89 ← Zig.callR (Zig.vindex i2 (86 : BitVec 64))
  let i90 ← Zig.callR (Zig.vindex i2 (87 : BitVec 64))
  let i91 ← Zig.callR (Zig.vindex i2 (88 : BitVec 64))
  let i92 ← Zig.callR (Zig.vindex i2 (89 : BitVec 64))
  let i93 ← Zig.callR (Zig.vindex i2 (90 : BitVec 64))
  let i94 ← Zig.callR (Zig.vindex i2 (91 : BitVec 64))
  let i95 ← Zig.callR (Zig.vindex i2 (92 : BitVec 64))
  let i96 ← Zig.callR (Zig.vindex i2 (93 : BitVec 64))
  let i97 ← Zig.callR (Zig.vindex i2 (94 : BitVec 64))
  let i98 ← Zig.callR (Zig.vindex i2 (95 : BitVec 64))
  let i99 ← Zig.callR (Zig.vindex i2 (96 : BitVec 64))
  let i100 ← Zig.callR (Zig.vindex i2 (97 : BitVec 64))
  let i101 ← Zig.callR (Zig.vindex i2 (98 : BitVec 64))
  let i102 ← Zig.callR (Zig.vindex i2 (99 : BitVec 64))
  let i103 ← Zig.callR (Zig.vindex i2 (100 : BitVec 64))
  let i104 ← Zig.callR (Zig.vindex i2 (101 : BitVec 64))
  let i105 ← Zig.callR (Zig.vindex i2 (102 : BitVec 64))
  let i106 ← Zig.callR (Zig.vindex i2 (103 : BitVec 64))
  let i107 ← Zig.callR (Zig.vindex i2 (104 : BitVec 64))
  let i108 ← Zig.callR (Zig.vindex i2 (105 : BitVec 64))
  let i109 ← Zig.callR (Zig.vindex i2 (106 : BitVec 64))
  let i110 ← Zig.callR (Zig.vindex i2 (107 : BitVec 64))
  let i111 ← Zig.callR (Zig.vindex i2 (108 : BitVec 64))
  let i112 ← Zig.callR (Zig.vindex i2 (109 : BitVec 64))
  let i113 ← Zig.callR (Zig.vindex i2 (110 : BitVec 64))
  let i114 ← Zig.callR (Zig.vindex i2 (111 : BitVec 64))
  let i115 ← Zig.callR (Zig.vindex i2 (112 : BitVec 64))
  let i116 ← Zig.callR (Zig.vindex i2 (113 : BitVec 64))
  let i117 ← Zig.callR (Zig.vindex i2 (114 : BitVec 64))
  let i118 ← Zig.callR (Zig.vindex i2 (115 : BitVec 64))
  let i119 ← Zig.callR (Zig.vindex i2 (116 : BitVec 64))
  let i120 ← Zig.callR (Zig.vindex i2 (117 : BitVec 64))
  let i121 ← Zig.callR (Zig.vindex i2 (118 : BitVec 64))
  let i122 ← Zig.callR (Zig.vindex i2 (119 : BitVec 64))
  let i123 ← Zig.callR (Zig.vindex i2 (120 : BitVec 64))
  let i124 ← Zig.callR (Zig.vindex i2 (121 : BitVec 64))
  let i125 ← Zig.callR (Zig.vindex i2 (122 : BitVec 64))
  let i126 ← Zig.callR (Zig.vindex i2 (123 : BitVec 64))
  let i127 ← Zig.callR (Zig.vindex i2 (124 : BitVec 64))
  let i128 ← Zig.callR (Zig.vindex i2 (125 : BitVec 64))
  let i129 ← Zig.callR (Zig.vindex i2 (126 : BitVec 64))
  let i130 ← Zig.callR (Zig.vindex i2 (127 : BitVec 64))
  let i131 ← Zig.callR (Zig.vindex i2 (128 : BitVec 64))
  let i132 ← Zig.callR (Zig.vindex i2 (129 : BitVec 64))
  let i133 ← Zig.callR (Zig.vindex i2 (130 : BitVec 64))
  let i134 ← Zig.callR (Zig.vindex i2 (131 : BitVec 64))
  let i135 ← Zig.callR (Zig.vindex i2 (132 : BitVec 64))
  let i136 ← Zig.callR (Zig.vindex i2 (133 : BitVec 64))
  let i137 ← Zig.callR (Zig.vindex i2 (134 : BitVec 64))
  let i138 ← Zig.callR (Zig.vindex i2 (135 : BitVec 64))
  let i139 ← Zig.callR (Zig.vindex i2 (136 : BitVec 64))
  let i140 ← Zig.callR (Zig.vindex i2 (137 : BitVec 64))
  let i141 ← Zig.callR (Zig.vindex i2 (138 : BitVec 64))
  let i142 ← Zig.callR (Zig.vindex i2 (139 : BitVec 64))
  let i143 ← Zig.callR (Zig.vindex i2 (140 : BitVec 64))
  let i144 ← Zig.callR (Zig.vindex i2 (141 : BitVec 64))
  let i145 ← Zig.callR (Zig.vindex i2 (142 : BitVec 64))
  let i146 ← Zig.callR (Zig.vindex i2 (143 : BitVec 64))
  let i147 ← Zig.callR (Zig.vindex i2 (144 : BitVec 64))
  let i148 ← Zig.callR (Zig.vindex i2 (145 : BitVec 64))
  let i149 ← Zig.callR (Zig.vindex i2 (146 : BitVec 64))
  let i150 ← Zig.callR (Zig.vindex i2 (147 : BitVec 64))
  let i151 ← Zig.callR (Zig.vindex i2 (148 : BitVec 64))
  let i152 ← Zig.callR (Zig.vindex i2 (149 : BitVec 64))
  let i153 ← Zig.callR (Zig.vindex i2 (150 : BitVec 64))
  let i154 ← Zig.callR (Zig.vindex i2 (151 : BitVec 64))
  let i155 ← Zig.callR (Zig.vindex i2 (152 : BitVec 64))
  let i156 ← Zig.callR (Zig.vindex i2 (153 : BitVec 64))
  let i157 ← Zig.callR (Zig.vindex i2 (154 : BitVec 64))
  let i158 ← Zig.callR (Zig.vindex i2 (155 : BitVec 64))
  let i159 ← Zig.callR (Zig.vindex i2 (156 : BitVec 64))
  let i160 ← Zig.callR (Zig.vindex i2 (157 : BitVec 64))
  let i161 ← Zig.callR (Zig.vindex i2 (158 : BitVec 64))
  let i162 ← Zig.callR (Zig.vindex i2 (159 : BitVec 64))
  let i163 ← Zig.callR (Zig.vindex i2 (160 : BitVec 64))
  let i164 ← Zig.callR (Zig.vindex i2 (161 : BitVec 64))
  let i165 ← Zig.callR (Zig.vindex i2 (162 : BitVec 64))
  let i166 ← Zig.callR (Zig.vindex i2 (163 : BitVec 64))
  let i167 ← Zig.callR (Zig.vindex i2 (164 : BitVec 64))
  let i168 ← Zig.callR (Zig.vindex i2 (165 : BitVec 64))
  let i169 ← Zig.callR (Zig.vindex i2 (166 : BitVec 64))
  toInt__anon_5feac96144d7.part170 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45 i46 i47 i48 i49 i50 i51 i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62 i63 i64 i65 i66 i67 i68 i69 i70 i71 i72 i73 i74 i75 i76 i77 i78 i79 i80 i81 i82 i83 i84 i85 i86 i87 i88 i89 i90 i91 i92 i93 i94 i95 i96 i97 i98 i99 i100 i101 i102 i103 i104 i105 i106 i107 i108 i109 i110 i111 i112 i113 i114 i115 i116 i117 i118 i119 i120 i121 i122 i123 i124 i125 i126 i127 i128 i129 i130 i131 i132 i133 i134 i135 i136 i137 i138 i139 i140 i141 i142 i143 i144 i145 i146 i147 i148 i149 i150 i151 i152 i153 i154 i155 i156 i157 i158 i159 i160 i161 i162 i163 i164 i165 i166 i167 i168 i169

def toInt__anon_5feac96144d7 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (pattern__anon_ba309b93d3ca p0 p1)
    let i3 ← Zig.callR (Zig.vindex i2 (0 : BitVec 64))
    let i4 ← Zig.callR (Zig.vindex i2 (1 : BitVec 64))
    let i5 ← Zig.callR (Zig.vindex i2 (2 : BitVec 64))
    let i6 ← Zig.callR (Zig.vindex i2 (3 : BitVec 64))
    let i7 ← Zig.callR (Zig.vindex i2 (4 : BitVec 64))
    let i8 ← Zig.callR (Zig.vindex i2 (5 : BitVec 64))
    let i9 ← Zig.callR (Zig.vindex i2 (6 : BitVec 64))
    let i10 ← Zig.callR (Zig.vindex i2 (7 : BitVec 64))
    let i11 ← Zig.callR (Zig.vindex i2 (8 : BitVec 64))
    let i12 ← Zig.callR (Zig.vindex i2 (9 : BitVec 64))
    let i13 ← Zig.callR (Zig.vindex i2 (10 : BitVec 64))
    let i14 ← Zig.callR (Zig.vindex i2 (11 : BitVec 64))
    let i15 ← Zig.callR (Zig.vindex i2 (12 : BitVec 64))
    let i16 ← Zig.callR (Zig.vindex i2 (13 : BitVec 64))
    let i17 ← Zig.callR (Zig.vindex i2 (14 : BitVec 64))
    let i18 ← Zig.callR (Zig.vindex i2 (15 : BitVec 64))
    let i19 ← Zig.callR (Zig.vindex i2 (16 : BitVec 64))
    let i20 ← Zig.callR (Zig.vindex i2 (17 : BitVec 64))
    let i21 ← Zig.callR (Zig.vindex i2 (18 : BitVec 64))
    let i22 ← Zig.callR (Zig.vindex i2 (19 : BitVec 64))
    let i23 ← Zig.callR (Zig.vindex i2 (20 : BitVec 64))
    let i24 ← Zig.callR (Zig.vindex i2 (21 : BitVec 64))
    let i25 ← Zig.callR (Zig.vindex i2 (22 : BitVec 64))
    let i26 ← Zig.callR (Zig.vindex i2 (23 : BitVec 64))
    let i27 ← Zig.callR (Zig.vindex i2 (24 : BitVec 64))
    let i28 ← Zig.callR (Zig.vindex i2 (25 : BitVec 64))
    let i29 ← Zig.callR (Zig.vindex i2 (26 : BitVec 64))
    let i30 ← Zig.callR (Zig.vindex i2 (27 : BitVec 64))
    let i31 ← Zig.callR (Zig.vindex i2 (28 : BitVec 64))
    let i32 ← Zig.callR (Zig.vindex i2 (29 : BitVec 64))
    let i33 ← Zig.callR (Zig.vindex i2 (30 : BitVec 64))
    let i34 ← Zig.callR (Zig.vindex i2 (31 : BitVec 64))
    let i35 ← Zig.callR (Zig.vindex i2 (32 : BitVec 64))
    let i36 ← Zig.callR (Zig.vindex i2 (33 : BitVec 64))
    let i37 ← Zig.callR (Zig.vindex i2 (34 : BitVec 64))
    let i38 ← Zig.callR (Zig.vindex i2 (35 : BitVec 64))
    let i39 ← Zig.callR (Zig.vindex i2 (36 : BitVec 64))
    let i40 ← Zig.callR (Zig.vindex i2 (37 : BitVec 64))
    let i41 ← Zig.callR (Zig.vindex i2 (38 : BitVec 64))
    let i42 ← Zig.callR (Zig.vindex i2 (39 : BitVec 64))
    let i43 ← Zig.callR (Zig.vindex i2 (40 : BitVec 64))
    let i44 ← Zig.callR (Zig.vindex i2 (41 : BitVec 64))
    let i45 ← Zig.callR (Zig.vindex i2 (42 : BitVec 64))
    let i46 ← Zig.callR (Zig.vindex i2 (43 : BitVec 64))
    let i47 ← Zig.callR (Zig.vindex i2 (44 : BitVec 64))
    let i48 ← Zig.callR (Zig.vindex i2 (45 : BitVec 64))
    let i49 ← Zig.callR (Zig.vindex i2 (46 : BitVec 64))
    let i50 ← Zig.callR (Zig.vindex i2 (47 : BitVec 64))
    let i51 ← Zig.callR (Zig.vindex i2 (48 : BitVec 64))
    let i52 ← Zig.callR (Zig.vindex i2 (49 : BitVec 64))
    let i53 ← Zig.callR (Zig.vindex i2 (50 : BitVec 64))
    let i54 ← Zig.callR (Zig.vindex i2 (51 : BitVec 64))
    let i55 ← Zig.callR (Zig.vindex i2 (52 : BitVec 64))
    let i56 ← Zig.callR (Zig.vindex i2 (53 : BitVec 64))
    let i57 ← Zig.callR (Zig.vindex i2 (54 : BitVec 64))
    let i58 ← Zig.callR (Zig.vindex i2 (55 : BitVec 64))
    let i59 ← Zig.callR (Zig.vindex i2 (56 : BitVec 64))
    let i60 ← Zig.callR (Zig.vindex i2 (57 : BitVec 64))
    let i61 ← Zig.callR (Zig.vindex i2 (58 : BitVec 64))
    let i62 ← Zig.callR (Zig.vindex i2 (59 : BitVec 64))
    let i63 ← Zig.callR (Zig.vindex i2 (60 : BitVec 64))
    let i64 ← Zig.callR (Zig.vindex i2 (61 : BitVec 64))
    let i65 ← Zig.callR (Zig.vindex i2 (62 : BitVec 64))
    let i66 ← Zig.callR (Zig.vindex i2 (63 : BitVec 64))
    let i67 ← Zig.callR (Zig.vindex i2 (64 : BitVec 64))
    let i68 ← Zig.callR (Zig.vindex i2 (65 : BitVec 64))
    let i69 ← Zig.callR (Zig.vindex i2 (66 : BitVec 64))
    let i70 ← Zig.callR (Zig.vindex i2 (67 : BitVec 64))
    let i71 ← Zig.callR (Zig.vindex i2 (68 : BitVec 64))
    let i72 ← Zig.callR (Zig.vindex i2 (69 : BitVec 64))
    toInt__anon_5feac96144d7.part73 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45 i46 i47 i48 i49 i50 i51 i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62 i63 i64 i65 i66 i67 i68 i69 i70 i71 i72) : Zig.MM toInt__anon_5feac96144d7Locals toInt__anon_5feac96144d7Exit).run' (default : toInt__anon_5feac96144d7Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] toInt__anon_5feac96144d7.loop267 toInt__anon_5feac96144d7.part170 toInt__anon_5feac96144d7.part73 toInt__anon_5feac96144d7

structure toInt257Locals where
  deriving Inhabited

inductive toInt257Exit where
  | ret (v : BitVec 64)

def toInt257 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (toInt__anon_5feac96144d7 p0 p1)
    pure (.ret i2)) : Zig.MM toInt257Locals toInt257Exit).run' (default : toInt257Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] toInt257

structure toInt__anon_3013d50d11ddLocals where
  h : BitVec 64
  local72 : BitVec 64
  deriving Inhabited

inductive toInt__anon_3013d50d11ddExit where
  | ret (v : BitVec 64)
  | br85
  | br81
  | br77
  | br74
  | rep75

def toInt__anon_3013d50d11dd.again75 : toInt__anon_3013d50d11ddExit → Bool
  | .rep75 => true
  | _ => false

def toInt__anon_3013d50d11dd.loop75 (i69 : BitVec 65) : Zig.MM toInt__anon_3013d50d11ddLocals toInt__anon_3013d50d11ddExit := do
  Zig.callM Zig.tick
  let i76 ← pure ((← get).local72)
  match ← ((do
    let i78 ← pure (i76)
    let i79 ← pure (Zig.lt false i78 (65 : BitVec 64))
    if i79 then (do
      match ← ((do
        let i82 ← Zig.intCast false false 7 i76
        let i83 ← pure (Zig.shr false i69 i82)
        let i84 ← pure (Zig.lt false i82 (65 : BitVec 7))
        match ← ((do
          if i84 then (do
            pure .br85)
          else (do
            throw (.site toInt__anon_3013d50d11ddLocals 88 .overflow))) : Zig.MM toInt__anon_3013d50d11ddLocals toInt__anon_3013d50d11ddExit) with
        | .br85 => (do
          let i90 ← pure (i83 &&& (1 : BitVec 65))
          let i91 ← pure (i90 == (1 : BitVec 65))
          if i91 then (do
            let i93 ← pure ((← get).h)
            let i94 ← Zig.callR (weight i76)
            let i95 ← pure (Zig.addWrap i93 i94)
            let _i96 ← modify (fun s => { s with h := i95 })
            pure .br81)
          else (do
            pure .br81))
        | e => pure e) : Zig.MM toInt__anon_3013d50d11ddLocals toInt__anon_3013d50d11ddExit) with
      | .br81 => (do
        pure .br77)
      | e => pure e)
    else (do
      pure .br74)) : Zig.MM toInt__anon_3013d50d11ddLocals toInt__anon_3013d50d11ddExit) with
  | .br77 => (do
    let i101 ← Zig.add false i76 (1 : BitVec 64) (safe := false)
    let _i102 ← modify (fun s => { s with local72 := i101 })
    pure .rep75)
  | e => pure e

def toInt__anon_3013d50d11dd (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (pattern__anon_c775f66b0a2f p0 p1)
    let i3 ← Zig.callR (Zig.vindex i2 (0 : BitVec 64))
    let i4 ← Zig.callR (Zig.vindex i2 (1 : BitVec 64))
    let i5 ← Zig.callR (Zig.vindex i2 (2 : BitVec 64))
    let i6 ← Zig.callR (Zig.vindex i2 (3 : BitVec 64))
    let i7 ← Zig.callR (Zig.vindex i2 (4 : BitVec 64))
    let i8 ← Zig.callR (Zig.vindex i2 (5 : BitVec 64))
    let i9 ← Zig.callR (Zig.vindex i2 (6 : BitVec 64))
    let i10 ← Zig.callR (Zig.vindex i2 (7 : BitVec 64))
    let i11 ← Zig.callR (Zig.vindex i2 (8 : BitVec 64))
    let i12 ← Zig.callR (Zig.vindex i2 (9 : BitVec 64))
    let i13 ← Zig.callR (Zig.vindex i2 (10 : BitVec 64))
    let i14 ← Zig.callR (Zig.vindex i2 (11 : BitVec 64))
    let i15 ← Zig.callR (Zig.vindex i2 (12 : BitVec 64))
    let i16 ← Zig.callR (Zig.vindex i2 (13 : BitVec 64))
    let i17 ← Zig.callR (Zig.vindex i2 (14 : BitVec 64))
    let i18 ← Zig.callR (Zig.vindex i2 (15 : BitVec 64))
    let i19 ← Zig.callR (Zig.vindex i2 (16 : BitVec 64))
    let i20 ← Zig.callR (Zig.vindex i2 (17 : BitVec 64))
    let i21 ← Zig.callR (Zig.vindex i2 (18 : BitVec 64))
    let i22 ← Zig.callR (Zig.vindex i2 (19 : BitVec 64))
    let i23 ← Zig.callR (Zig.vindex i2 (20 : BitVec 64))
    let i24 ← Zig.callR (Zig.vindex i2 (21 : BitVec 64))
    let i25 ← Zig.callR (Zig.vindex i2 (22 : BitVec 64))
    let i26 ← Zig.callR (Zig.vindex i2 (23 : BitVec 64))
    let i27 ← Zig.callR (Zig.vindex i2 (24 : BitVec 64))
    let i28 ← Zig.callR (Zig.vindex i2 (25 : BitVec 64))
    let i29 ← Zig.callR (Zig.vindex i2 (26 : BitVec 64))
    let i30 ← Zig.callR (Zig.vindex i2 (27 : BitVec 64))
    let i31 ← Zig.callR (Zig.vindex i2 (28 : BitVec 64))
    let i32 ← Zig.callR (Zig.vindex i2 (29 : BitVec 64))
    let i33 ← Zig.callR (Zig.vindex i2 (30 : BitVec 64))
    let i34 ← Zig.callR (Zig.vindex i2 (31 : BitVec 64))
    let i35 ← Zig.callR (Zig.vindex i2 (32 : BitVec 64))
    let i36 ← Zig.callR (Zig.vindex i2 (33 : BitVec 64))
    let i37 ← Zig.callR (Zig.vindex i2 (34 : BitVec 64))
    let i38 ← Zig.callR (Zig.vindex i2 (35 : BitVec 64))
    let i39 ← Zig.callR (Zig.vindex i2 (36 : BitVec 64))
    let i40 ← Zig.callR (Zig.vindex i2 (37 : BitVec 64))
    let i41 ← Zig.callR (Zig.vindex i2 (38 : BitVec 64))
    let i42 ← Zig.callR (Zig.vindex i2 (39 : BitVec 64))
    let i43 ← Zig.callR (Zig.vindex i2 (40 : BitVec 64))
    let i44 ← Zig.callR (Zig.vindex i2 (41 : BitVec 64))
    let i45 ← Zig.callR (Zig.vindex i2 (42 : BitVec 64))
    let i46 ← Zig.callR (Zig.vindex i2 (43 : BitVec 64))
    let i47 ← Zig.callR (Zig.vindex i2 (44 : BitVec 64))
    let i48 ← Zig.callR (Zig.vindex i2 (45 : BitVec 64))
    let i49 ← Zig.callR (Zig.vindex i2 (46 : BitVec 64))
    let i50 ← Zig.callR (Zig.vindex i2 (47 : BitVec 64))
    let i51 ← Zig.callR (Zig.vindex i2 (48 : BitVec 64))
    let i52 ← Zig.callR (Zig.vindex i2 (49 : BitVec 64))
    let i53 ← Zig.callR (Zig.vindex i2 (50 : BitVec 64))
    let i54 ← Zig.callR (Zig.vindex i2 (51 : BitVec 64))
    let i55 ← Zig.callR (Zig.vindex i2 (52 : BitVec 64))
    let i56 ← Zig.callR (Zig.vindex i2 (53 : BitVec 64))
    let i57 ← Zig.callR (Zig.vindex i2 (54 : BitVec 64))
    let i58 ← Zig.callR (Zig.vindex i2 (55 : BitVec 64))
    let i59 ← Zig.callR (Zig.vindex i2 (56 : BitVec 64))
    let i60 ← Zig.callR (Zig.vindex i2 (57 : BitVec 64))
    let i61 ← Zig.callR (Zig.vindex i2 (58 : BitVec 64))
    let i62 ← Zig.callR (Zig.vindex i2 (59 : BitVec 64))
    let i63 ← Zig.callR (Zig.vindex i2 (60 : BitVec 64))
    let i64 ← Zig.callR (Zig.vindex i2 (61 : BitVec 64))
    let i65 ← Zig.callR (Zig.vindex i2 (62 : BitVec 64))
    let i66 ← Zig.callR (Zig.vindex i2 (63 : BitVec 64))
    let i67 ← Zig.callR (Zig.vindex i2 (64 : BitVec 64))
    let i68 ← pure ((⟨(set_option maxRecDepth 1032 in #v[i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28, i29, i30, i31, i32, i33, i34, i35, i36, i37, i38, i39, i40, i41, i42, i43, i44, i45, i46, i47, i48, i49, i50, i51, i52, i53, i54, i55, i56, i57, i58, i59, i60, i61, i62, i63, i64, i65, i66, i67])⟩ : Zig.Vec (Bool) 65))
    let i69 ← Zig.reprCast (BitVec 65) (i68 : Zig.Vec (Bool) 65)
    let _i71 ← modify (fun s => { s with h := (0 : BitVec 64) })
    let _i73 ← modify (fun s => { s with local72 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (toInt__anon_3013d50d11dd.loop75 i69) toInt__anon_3013d50d11dd.again75) : Zig.MM toInt__anon_3013d50d11ddLocals toInt__anon_3013d50d11ddExit) with
    | .br74 => (do
      let i104 ← pure ((← get).h)
      pure (.ret i104))
    | e => pure e) : Zig.MM toInt__anon_3013d50d11ddLocals toInt__anon_3013d50d11ddExit).run' (default : toInt__anon_3013d50d11ddLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] toInt__anon_3013d50d11dd.loop75 toInt__anon_3013d50d11dd

structure toInt65Locals where
  deriving Inhabited

inductive toInt65Exit where
  | ret (v : BitVec 64)

def toInt65 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (toInt__anon_3013d50d11dd p0 p1)
    pure (.ret i2)) : Zig.MM toInt65Locals toInt65Exit).run' (default : toInt65Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] toInt65

end BoolCasts