-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"generic","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["enable_select_opt","ete","fp_armv8","fuse_adrp_add","fuse_aes","neon","trbe","use_postra_scheduler"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
import ZigLean


namespace StdSha2

structure crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_Options where
  deriving Repr, Inhabited, DecidableEq

structure crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512 where
  s : Vector (BitVec 64) 8
  buf : Vector (BitVec 8) 128
  buf_len : BitVec 8
  total_len : BitVec 128
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512 :=
  Zig.Enc.record 224 16 (fun (v : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512) => (v.s, v.buf, v.buf_len, v.total_len)) (fun t => ({ s := t.1, buf := t.2.1, buf_len := t.2.2.1, total_len := t.2.2.2 } : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Vector (BitVec 64) 8)) (Zig.Enc.Parts.cons 80 (inferInstance : Zig.Enc (Vector (BitVec 8) 128)) (Zig.Enc.Parts.cons 208 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 128))))))

structure crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_Options where
  deriving Repr, Inhabited, DecidableEq

structure crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256 where
  s : Vector (BitVec 32) 8
  buf : Vector (BitVec 8) 64
  buf_len : BitVec 8
  total_len : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256 :=
  Zig.Enc.record 112 16 (fun (v : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256) => (v.s, v.buf, v.buf_len, v.total_len)) (fun t => ({ s := t.1, buf := t.2.1, buf_len := t.2.2.1, total_len := t.2.2.2 } : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Vector (BitVec 32) 8)) (Zig.Enc.Parts.cons 40 (inferInstance : Zig.Enc (Vector (BitVec 8) 64)) (Zig.Enc.Parts.cons 104 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 32 (inferInstance : Zig.Enc (BitVec 64))))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure mem_asBytes__anon_9ae103b3ec25Locals where
  deriving Inhabited

inductive mem_asBytes__anon_9ae103b3ec25Exit where
  | ret (v : Zig.Ptr)

def mem_asBytes__anon_9ae103b3ec25 (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure (p0)
    pure (.ret i1)) : Zig.MM mem_asBytes__anon_9ae103b3ec25Locals mem_asBytes__anon_9ae103b3ec25Exit).run' (default : mem_asBytes__anon_9ae103b3ec25Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_asBytes__anon_9ae103b3ec25

structure math_rotr__anon_40479be1b309Locals where
  deriving Inhabited

inductive math_rotr__anon_40479be1b309Exit where
  | ret (v : BitVec 32)

def math_rotr__anon_40479be1b309 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.mod false p1 (32 : BitVec 32)
    let i3 ← Zig.intCast false false 5 i2
    let i4 ← pure (Zig.shr false p0 i3)
    let i5 ← pure (~~~i3)
    let i6 ← pure (Zig.addWrap (1 : BitVec 5) i5)
    let i7 ← pure (Zig.shl p0 i6)
    let i8 ← pure (i4 ||| i7)
    pure (.ret i8)) : Zig.M math_rotr__anon_40479be1b309Locals math_rotr__anon_40479be1b309Exit).run' (default : math_rotr__anon_40479be1b309Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_rotr__anon_40479be1b309

structure crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals where
  s : Zig.Ptr
  local4 : BitVec 64
  i : BitVec 64
  v : Zig.Ptr
  local3508 : BitVec 64
  deriving Inhabited

inductive crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit where
  | ret
  | br16
  | br24 (v : BitVec 32)
  | br10
  | br7
  | br46
  | br55
  | br64
  | br74
  | br84
  | br95
  | br107
  | br117
  | br128
  | br39
  | br37
  | br148
  | br201
  | br253
  | br306
  | br358
  | br411
  | br463
  | br516
  | br568
  | br621
  | br673
  | br726
  | br778
  | br831
  | br883
  | br936
  | br988
  | br1041
  | br1093
  | br1146
  | br1198
  | br1251
  | br1303
  | br1356
  | br1408
  | br1461
  | br1513
  | br1566
  | br1618
  | br1671
  | br1723
  | br1776
  | br1828
  | br1881
  | br1933
  | br1986
  | br2038
  | br2091
  | br2143
  | br2196
  | br2248
  | br2301
  | br2353
  | br2406
  | br2458
  | br2511
  | br2563
  | br2616
  | br2668
  | br2721
  | br2773
  | br2826
  | br2878
  | br2931
  | br2983
  | br3036
  | br3088
  | br3141
  | br3193
  | br3246
  | br3298
  | br3351
  | br3403
  | br3456
  | br3515
  | br3512
  | rep8
  | rep38
  | rep3513

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.again3513 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit → Bool
  | .rep3513 => true
  | _ => false

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.again38 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit → Bool
  | .rep38 => true
  | _ => false

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.again8 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit → Bool
  | .rep8 => true
  | _ => false

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop3513 (i3510 : Zig.Ptr) (i3511 : Vector (BitVec 32) 8) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  Zig.callM Zig.tick
  let i3514 ← pure ((← get).local3508)
  match ← ((do
    let i3516 ← pure (i3514)
    let i3517 ← pure (Zig.lt false i3516 (8 : BitVec 64))
    if i3517 then (do
      let i3519 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i3514) >>= fun _ => Zig.callM (Zig.ptrProject i3510 (·.elem 4 i3514))
      let i3520 ← Zig.callR (Zig.vindex i3511 i3514)
      let i3521 ← Zig.load (BitVec 32) 4 i3519
      let i3522 ← pure (Zig.addWrap i3521 i3520)
      let _i3523 ← Zig.store (α := BitVec 32) 4 i3519 i3522
      pure .br3515)
    else (do
      pure .br3512)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br3515 => (do
    let i3526 ← Zig.add false i3514 (1 : BitVec 64) (safe := false)
    let _i3527 ← modify (fun s => { s with local3508 := i3526 })
    pure .rep3513)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38 (i2 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i40 ← pure ((← get).i)
    let i41 ← pure (i40)
    let i42 ← pure (Zig.lt false i41 (64 : BitVec 64))
    if i42 then (do
      let i44 ← pure ((← get).i)
      let i45 ← pure (Zig.lt false i44 (64 : BitVec 64))
      match ← ((do
        if i45 then (do
          pure .br46)
        else (do
          throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 49 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br46 => (do
        let i51 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i44) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 4 i44))
        let i52 ← pure ((← get).i)
        let i53 ← Zig.sub false i52 (16 : BitVec 64)
        let i54 ← pure (Zig.lt false i53 (64 : BitVec 64))
        match ← ((do
          if i54 then (do
            pure .br55)
          else (do
            throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 58 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br55 => (do
          let i60 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i53 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i53))
          let i61 ← pure ((← get).i)
          let i62 ← Zig.sub false i61 (7 : BitVec 64)
          let i63 ← pure (Zig.lt false i62 (64 : BitVec 64))
          match ← ((do
            if i63 then (do
              pure .br64)
            else (do
              throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 67 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br64 => (do
            let i69 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i62 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i62))
            let i70 ← pure (Zig.addWrap i60 i69)
            let i71 ← pure ((← get).i)
            let i72 ← Zig.sub false i71 (15 : BitVec 64)
            let i73 ← pure (Zig.lt false i72 (64 : BitVec 64))
            match ← ((do
              if i73 then (do
                pure .br74)
              else (do
                throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 77 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br74 => (do
              let i79 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i72 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i72))
              let i80 ← Zig.callR (math_rotr__anon_40479be1b309 i79 (7 : BitVec 32))
              let i81 ← pure ((← get).i)
              let i82 ← Zig.sub false i81 (15 : BitVec 64)
              let i83 ← pure (Zig.lt false i82 (64 : BitVec 64))
              match ← ((do
                if i83 then (do
                  pure .br84)
                else (do
                  throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 87 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
              | .br84 => (do
                let i89 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i82 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i82))
                let i90 ← Zig.callR (math_rotr__anon_40479be1b309 i89 (18 : BitVec 32))
                let i91 ← pure (i80 ^^^ i90)
                let i92 ← pure ((← get).i)
                let i93 ← Zig.sub false i92 (15 : BitVec 64)
                let i94 ← pure (Zig.lt false i93 (64 : BitVec 64))
                match ← ((do
                  if i94 then (do
                    pure .br95)
                  else (do
                    throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 98 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
                | .br95 => (do
                  let i100 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i93 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i93))
                  let i101 ← pure (Zig.shr false i100 (3 : BitVec 5))
                  let i102 ← pure (i91 ^^^ i101)
                  let i103 ← pure (Zig.addWrap i70 i102)
                  let i104 ← pure ((← get).i)
                  let i105 ← Zig.sub false i104 (2 : BitVec 64)
                  let i106 ← pure (Zig.lt false i105 (64 : BitVec 64))
                  match ← ((do
                    if i106 then (do
                      pure .br107)
                    else (do
                      throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 110 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
                  | .br107 => (do
                    let i112 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i105 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i105))
                    let i113 ← Zig.callR (math_rotr__anon_40479be1b309 i112 (17 : BitVec 32))
                    let i114 ← pure ((← get).i)
                    let i115 ← Zig.sub false i114 (2 : BitVec 64)
                    let i116 ← pure (Zig.lt false i115 (64 : BitVec 64))
                    match ← ((do
                      if i116 then (do
                        pure .br117)
                      else (do
                        throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 120 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
                    | .br117 => (do
                      let i122 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i115 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i115))
                      let i123 ← Zig.callR (math_rotr__anon_40479be1b309 i122 (19 : BitVec 32))
                      let i124 ← pure (i113 ^^^ i123)
                      let i125 ← pure ((← get).i)
                      let i126 ← Zig.sub false i125 (2 : BitVec 64)
                      let i127 ← pure (Zig.lt false i126 (64 : BitVec 64))
                      match ← ((do
                        if i127 then (do
                          pure .br128)
                        else (do
                          throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 131 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
                      | .br128 => (do
                        let i133 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i126 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i126))
                        let i134 ← pure (Zig.shr false i133 (10 : BitVec 5))
                        let i135 ← pure (i124 ^^^ i134)
                        let i136 ← pure (Zig.addWrap i103 i135)
                        let _i137 ← Zig.store (α := BitVec 32) 4 i51 i136
                        let i138 ← pure ((← get).i)
                        let i139 ← Zig.add false i138 (1 : BitVec 64)
                        let _i140 ← modify (fun s => { s with i := i139 })
                        pure .br39)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br37)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br39 => (do
    pure .rep38)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8 (i2 : Zig.Ptr) (i6 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  Zig.callM Zig.tick
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (Zig.lt false i11 (16 : BitVec 64))
    if i12 then (do
      let i14 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i9) >>= fun _ => Zig.callM (Zig.ptrProject i6 (·.elem 4 i9))
      let i15 ← pure (Zig.lt false i9 (64 : BitVec 64))
      match ← ((do
        if i15 then (do
          pure .br16)
        else (do
          throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals 19 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br16 => (do
        let i21 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i9) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 4 i9))
        let i22 ← Zig.callM (mem_asBytes__anon_9ae103b3ec25 i14)
        let i23 ← pure (i22)
        match ← ((do
          let i25 ← Zig.load (Vector (BitVec 8) 4) 1 i23
          let i26 ← (pure (Zig.BitCast.ofLanes (i25)) : Zig.Result (BitVec 32))
          let i27 ← pure (Zig.byteSwap i26)
          pure (.br24 i27)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br24 v24 => (do
          let _i29 ← Zig.store (α := BitVec 32) 4 i21 v24
          pure .br10)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br10 => (do
    let i32 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i33 ← modify (fun s => { s with local4 := i32 })
    pure .rep8)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part3246 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i3247 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
    let i3248 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i3249 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i3250 ← Zig.callR (math_rotr__anon_40479be1b309 i3249 (6 : BitVec 32))
    let i3251 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i3252 ← Zig.callR (math_rotr__anon_40479be1b309 i3251 (11 : BitVec 32))
    let i3253 ← pure (i3250 ^^^ i3252)
    let i3254 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i3255 ← Zig.callR (math_rotr__anon_40479be1b309 i3254 (25 : BitVec 32))
    let i3256 ← pure (i3253 ^^^ i3255)
    let i3257 ← pure (Zig.addWrap i3248 i3256)
    let i3258 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i3259 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i3260 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i3261 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i3262 ← pure (i3260 ^^^ i3261)
    let i3263 ← pure (i3259 &&& i3262)
    let i3264 ← pure (i3258 ^^^ i3263)
    let i3265 ← pure (Zig.addWrap i3257 i3264)
    let i3266 ← pure (Zig.addWrap i3265 (2361852424 : BitVec 32))
    let i3267 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (59 : BitVec 64)))
    let i3268 ← pure (Zig.addWrap i3266 i3267)
    let _i3269 ← Zig.store (α := BitVec 32) 4 i3247 i3268
    let i3270 ← pure i144
    let i3271 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i3272 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i3273 ← pure (Zig.addWrap i3271 i3272)
    let _i3274 ← Zig.store (α := BitVec 32) 4 i3270 i3273
    let i3275 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
    let i3276 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i3277 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i3278 ← Zig.callR (math_rotr__anon_40479be1b309 i3277 (2 : BitVec 32))
    let i3279 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i3280 ← Zig.callR (math_rotr__anon_40479be1b309 i3279 (13 : BitVec 32))
    let i3281 ← pure (i3278 ^^^ i3280)
    let i3282 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i3283 ← Zig.callR (math_rotr__anon_40479be1b309 i3282 (22 : BitVec 32))
    let i3284 ← pure (i3281 ^^^ i3283)
    let i3285 ← pure (Zig.addWrap i3276 i3284)
    let i3286 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i3287 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i3288 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i3289 ← pure (i3287 ||| i3288)
    let i3290 ← pure (i3286 &&& i3289)
    let i3291 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i3292 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i3293 ← pure (i3291 &&& i3292)
    let i3294 ← pure (i3290 ||| i3293)
    let i3295 ← pure (Zig.addWrap i3285 i3294)
    let _i3296 ← Zig.store (α := BitVec 32) 4 i3275 i3295
    pure .br3246) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br3246 => (do
    match ← ((do
      let i3299 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
      let i3300 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i3301 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i3302 ← Zig.callR (math_rotr__anon_40479be1b309 i3301 (6 : BitVec 32))
      let i3303 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i3304 ← Zig.callR (math_rotr__anon_40479be1b309 i3303 (11 : BitVec 32))
      let i3305 ← pure (i3302 ^^^ i3304)
      let i3306 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i3307 ← Zig.callR (math_rotr__anon_40479be1b309 i3306 (25 : BitVec 32))
      let i3308 ← pure (i3305 ^^^ i3307)
      let i3309 ← pure (Zig.addWrap i3300 i3308)
      let i3310 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i3311 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i3312 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i3313 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i3314 ← pure (i3312 ^^^ i3313)
      let i3315 ← pure (i3311 &&& i3314)
      let i3316 ← pure (i3310 ^^^ i3315)
      let i3317 ← pure (Zig.addWrap i3309 i3316)
      let i3318 ← pure (Zig.addWrap i3317 (2428436474 : BitVec 32))
      let i3319 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (60 : BitVec 64)))
      let i3320 ← Zig.load (BitVec 32) 16 i3319
      let i3321 ← pure (Zig.addWrap i3318 i3320)
      let _i3322 ← Zig.store (α := BitVec 32) 4 i3299 i3321
      let i3323 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
      let i3324 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i3325 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i3326 ← pure (Zig.addWrap i3324 i3325)
      let _i3327 ← Zig.store (α := BitVec 32) 4 i3323 i3326
      let i3328 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
      let i3329 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i3330 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i3331 ← Zig.callR (math_rotr__anon_40479be1b309 i3330 (2 : BitVec 32))
      let i3332 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i3333 ← Zig.callR (math_rotr__anon_40479be1b309 i3332 (13 : BitVec 32))
      let i3334 ← pure (i3331 ^^^ i3333)
      let i3335 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i3336 ← Zig.callR (math_rotr__anon_40479be1b309 i3335 (22 : BitVec 32))
      let i3337 ← pure (i3334 ^^^ i3336)
      let i3338 ← pure (Zig.addWrap i3329 i3337)
      let i3339 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i3340 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i3341 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i3342 ← pure (i3340 ||| i3341)
      let i3343 ← pure (i3339 &&& i3342)
      let i3344 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i3345 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i3346 ← pure (i3344 &&& i3345)
      let i3347 ← pure (i3343 ||| i3346)
      let i3348 ← pure (Zig.addWrap i3338 i3347)
      let _i3349 ← Zig.store (α := BitVec 32) 4 i3328 i3348
      pure .br3298) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br3298 => (do
      match ← ((do
        let i3352 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
        let i3353 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i3354 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i3355 ← Zig.callR (math_rotr__anon_40479be1b309 i3354 (6 : BitVec 32))
        let i3356 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i3357 ← Zig.callR (math_rotr__anon_40479be1b309 i3356 (11 : BitVec 32))
        let i3358 ← pure (i3355 ^^^ i3357)
        let i3359 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i3360 ← Zig.callR (math_rotr__anon_40479be1b309 i3359 (25 : BitVec 32))
        let i3361 ← pure (i3358 ^^^ i3360)
        let i3362 ← pure (Zig.addWrap i3353 i3361)
        let i3363 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i3364 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i3365 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i3366 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i3367 ← pure (i3365 ^^^ i3366)
        let i3368 ← pure (i3364 &&& i3367)
        let i3369 ← pure (i3363 ^^^ i3368)
        let i3370 ← pure (Zig.addWrap i3362 i3369)
        let i3371 ← pure (Zig.addWrap i3370 (2756734187 : BitVec 32))
        let i3372 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (61 : BitVec 64)))
        let i3373 ← pure (Zig.addWrap i3371 i3372)
        let _i3374 ← Zig.store (α := BitVec 32) 4 i3352 i3373
        let i3375 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
        let i3376 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i3377 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i3378 ← pure (Zig.addWrap i3376 i3377)
        let _i3379 ← Zig.store (α := BitVec 32) 4 i3375 i3378
        let i3380 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
        let i3381 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i3382 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i3383 ← Zig.callR (math_rotr__anon_40479be1b309 i3382 (2 : BitVec 32))
        let i3384 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i3385 ← Zig.callR (math_rotr__anon_40479be1b309 i3384 (13 : BitVec 32))
        let i3386 ← pure (i3383 ^^^ i3385)
        let i3387 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i3388 ← Zig.callR (math_rotr__anon_40479be1b309 i3387 (22 : BitVec 32))
        let i3389 ← pure (i3386 ^^^ i3388)
        let i3390 ← pure (Zig.addWrap i3381 i3389)
        let i3391 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i3392 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i3393 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i3394 ← pure (i3392 ||| i3393)
        let i3395 ← pure (i3391 &&& i3394)
        let i3396 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i3397 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i3398 ← pure (i3396 &&& i3397)
        let i3399 ← pure (i3395 ||| i3398)
        let i3400 ← pure (Zig.addWrap i3390 i3399)
        let _i3401 ← Zig.store (α := BitVec 32) 4 i3380 i3400
        pure .br3351) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br3351 => (do
        match ← ((do
          let i3404 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
          let i3405 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i3406 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i3407 ← Zig.callR (math_rotr__anon_40479be1b309 i3406 (6 : BitVec 32))
          let i3408 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i3409 ← Zig.callR (math_rotr__anon_40479be1b309 i3408 (11 : BitVec 32))
          let i3410 ← pure (i3407 ^^^ i3409)
          let i3411 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i3412 ← Zig.callR (math_rotr__anon_40479be1b309 i3411 (25 : BitVec 32))
          let i3413 ← pure (i3410 ^^^ i3412)
          let i3414 ← pure (Zig.addWrap i3405 i3413)
          let i3415 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i3416 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i3417 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i3418 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i3419 ← pure (i3417 ^^^ i3418)
          let i3420 ← pure (i3416 &&& i3419)
          let i3421 ← pure (i3415 ^^^ i3420)
          let i3422 ← pure (Zig.addWrap i3414 i3421)
          let i3423 ← pure (Zig.addWrap i3422 (3204031479 : BitVec 32))
          let i3424 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (62 : BitVec 64)))
          let i3425 ← Zig.load (BitVec 32) 8 i3424
          let i3426 ← pure (Zig.addWrap i3423 i3425)
          let _i3427 ← Zig.store (α := BitVec 32) 4 i3404 i3426
          let i3428 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
          let i3429 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i3430 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i3431 ← pure (Zig.addWrap i3429 i3430)
          let _i3432 ← Zig.store (α := BitVec 32) 4 i3428 i3431
          let i3433 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
          let i3434 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i3435 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i3436 ← Zig.callR (math_rotr__anon_40479be1b309 i3435 (2 : BitVec 32))
          let i3437 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i3438 ← Zig.callR (math_rotr__anon_40479be1b309 i3437 (13 : BitVec 32))
          let i3439 ← pure (i3436 ^^^ i3438)
          let i3440 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i3441 ← Zig.callR (math_rotr__anon_40479be1b309 i3440 (22 : BitVec 32))
          let i3442 ← pure (i3439 ^^^ i3441)
          let i3443 ← pure (Zig.addWrap i3434 i3442)
          let i3444 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i3445 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i3446 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i3447 ← pure (i3445 ||| i3446)
          let i3448 ← pure (i3444 &&& i3447)
          let i3449 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i3450 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i3451 ← pure (i3449 &&& i3450)
          let i3452 ← pure (i3448 ||| i3451)
          let i3453 ← pure (Zig.addWrap i3443 i3452)
          let _i3454 ← Zig.store (α := BitVec 32) 4 i3433 i3453
          pure .br3403) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br3403 => (do
          match ← ((do
            let i3457 ← pure i144
            let i3458 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i3459 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i3460 ← Zig.callR (math_rotr__anon_40479be1b309 i3459 (6 : BitVec 32))
            let i3461 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i3462 ← Zig.callR (math_rotr__anon_40479be1b309 i3461 (11 : BitVec 32))
            let i3463 ← pure (i3460 ^^^ i3462)
            let i3464 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i3465 ← Zig.callR (math_rotr__anon_40479be1b309 i3464 (25 : BitVec 32))
            let i3466 ← pure (i3463 ^^^ i3465)
            let i3467 ← pure (Zig.addWrap i3458 i3466)
            let i3468 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i3469 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i3470 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i3471 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i3472 ← pure (i3470 ^^^ i3471)
            let i3473 ← pure (i3469 &&& i3472)
            let i3474 ← pure (i3468 ^^^ i3473)
            let i3475 ← pure (Zig.addWrap i3467 i3474)
            let i3476 ← pure (Zig.addWrap i3475 (3329325298 : BitVec 32))
            let i3477 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (63 : BitVec 64)))
            let i3478 ← pure (Zig.addWrap i3476 i3477)
            let _i3479 ← Zig.store (α := BitVec 32) 4 i3457 i3478
            let i3480 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
            let i3481 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i3482 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i3483 ← pure (Zig.addWrap i3481 i3482)
            let _i3484 ← Zig.store (α := BitVec 32) 4 i3480 i3483
            let i3485 ← pure i144
            let i3486 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i3487 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i3488 ← Zig.callR (math_rotr__anon_40479be1b309 i3487 (2 : BitVec 32))
            let i3489 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i3490 ← Zig.callR (math_rotr__anon_40479be1b309 i3489 (13 : BitVec 32))
            let i3491 ← pure (i3488 ^^^ i3490)
            let i3492 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i3493 ← Zig.callR (math_rotr__anon_40479be1b309 i3492 (22 : BitVec 32))
            let i3494 ← pure (i3491 ^^^ i3493)
            let i3495 ← pure (Zig.addWrap i3486 i3494)
            let i3496 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i3497 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i3498 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i3499 ← pure (i3497 ||| i3498)
            let i3500 ← pure (i3496 &&& i3499)
            let i3501 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i3502 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i3503 ← pure (i3501 &&& i3502)
            let i3504 ← pure (i3500 ||| i3503)
            let i3505 ← pure (Zig.addWrap i3495 i3504)
            let _i3506 ← Zig.store (α := BitVec 32) 4 i3485 i3505
            pure .br3456) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br3456 => (do
            let _i3509 ← modify (fun s => { s with local3508 := (0 : BitVec 64) })
            let i3510 ← pure p0
            let i3511 ← Zig.load (Vector (BitVec 32) 8) 4 i144
            match ← ((do
              Zig.loop (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop3513 i3510 i3511) crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.again3513) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br3512 => (do
              pure .ret)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2931 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i2932 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
    let i2933 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2934 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2935 ← Zig.callR (math_rotr__anon_40479be1b309 i2934 (6 : BitVec 32))
    let i2936 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2937 ← Zig.callR (math_rotr__anon_40479be1b309 i2936 (11 : BitVec 32))
    let i2938 ← pure (i2935 ^^^ i2937)
    let i2939 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2940 ← Zig.callR (math_rotr__anon_40479be1b309 i2939 (25 : BitVec 32))
    let i2941 ← pure (i2938 ^^^ i2940)
    let i2942 ← pure (Zig.addWrap i2933 i2941)
    let i2943 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2944 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2945 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2946 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2947 ← pure (i2945 ^^^ i2946)
    let i2948 ← pure (i2944 &&& i2947)
    let i2949 ← pure (i2943 ^^^ i2948)
    let i2950 ← pure (Zig.addWrap i2942 i2949)
    let i2951 ← pure (Zig.addWrap i2950 (1322822218 : BitVec 32))
    let i2952 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (53 : BitVec 64)))
    let i2953 ← pure (Zig.addWrap i2951 i2952)
    let _i2954 ← Zig.store (α := BitVec 32) 4 i2932 i2953
    let i2955 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
    let i2956 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2957 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2958 ← pure (Zig.addWrap i2956 i2957)
    let _i2959 ← Zig.store (α := BitVec 32) 4 i2955 i2958
    let i2960 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
    let i2961 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2962 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2963 ← Zig.callR (math_rotr__anon_40479be1b309 i2962 (2 : BitVec 32))
    let i2964 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2965 ← Zig.callR (math_rotr__anon_40479be1b309 i2964 (13 : BitVec 32))
    let i2966 ← pure (i2963 ^^^ i2965)
    let i2967 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2968 ← Zig.callR (math_rotr__anon_40479be1b309 i2967 (22 : BitVec 32))
    let i2969 ← pure (i2966 ^^^ i2968)
    let i2970 ← pure (Zig.addWrap i2961 i2969)
    let i2971 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2972 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2973 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2974 ← pure (i2972 ||| i2973)
    let i2975 ← pure (i2971 &&& i2974)
    let i2976 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2977 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2978 ← pure (i2976 &&& i2977)
    let i2979 ← pure (i2975 ||| i2978)
    let i2980 ← pure (Zig.addWrap i2970 i2979)
    let _i2981 ← Zig.store (α := BitVec 32) 4 i2960 i2980
    pure .br2931) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br2931 => (do
    match ← ((do
      let i2984 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
      let i2985 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2986 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2987 ← Zig.callR (math_rotr__anon_40479be1b309 i2986 (6 : BitVec 32))
      let i2988 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2989 ← Zig.callR (math_rotr__anon_40479be1b309 i2988 (11 : BitVec 32))
      let i2990 ← pure (i2987 ^^^ i2989)
      let i2991 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2992 ← Zig.callR (math_rotr__anon_40479be1b309 i2991 (25 : BitVec 32))
      let i2993 ← pure (i2990 ^^^ i2992)
      let i2994 ← pure (Zig.addWrap i2985 i2993)
      let i2995 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2996 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2997 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2998 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2999 ← pure (i2997 ^^^ i2998)
      let i3000 ← pure (i2996 &&& i2999)
      let i3001 ← pure (i2995 ^^^ i3000)
      let i3002 ← pure (Zig.addWrap i2994 i3001)
      let i3003 ← pure (Zig.addWrap i3002 (1537002063 : BitVec 32))
      let i3004 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (54 : BitVec 64)))
      let i3005 ← Zig.load (BitVec 32) 8 i3004
      let i3006 ← pure (Zig.addWrap i3003 i3005)
      let _i3007 ← Zig.store (α := BitVec 32) 4 i2984 i3006
      let i3008 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
      let i3009 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i3010 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i3011 ← pure (Zig.addWrap i3009 i3010)
      let _i3012 ← Zig.store (α := BitVec 32) 4 i3008 i3011
      let i3013 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
      let i3014 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i3015 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i3016 ← Zig.callR (math_rotr__anon_40479be1b309 i3015 (2 : BitVec 32))
      let i3017 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i3018 ← Zig.callR (math_rotr__anon_40479be1b309 i3017 (13 : BitVec 32))
      let i3019 ← pure (i3016 ^^^ i3018)
      let i3020 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i3021 ← Zig.callR (math_rotr__anon_40479be1b309 i3020 (22 : BitVec 32))
      let i3022 ← pure (i3019 ^^^ i3021)
      let i3023 ← pure (Zig.addWrap i3014 i3022)
      let i3024 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i3025 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i3026 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i3027 ← pure (i3025 ||| i3026)
      let i3028 ← pure (i3024 &&& i3027)
      let i3029 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i3030 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i3031 ← pure (i3029 &&& i3030)
      let i3032 ← pure (i3028 ||| i3031)
      let i3033 ← pure (Zig.addWrap i3023 i3032)
      let _i3034 ← Zig.store (α := BitVec 32) 4 i3013 i3033
      pure .br2983) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br2983 => (do
      match ← ((do
        let i3037 ← pure i144
        let i3038 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i3039 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i3040 ← Zig.callR (math_rotr__anon_40479be1b309 i3039 (6 : BitVec 32))
        let i3041 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i3042 ← Zig.callR (math_rotr__anon_40479be1b309 i3041 (11 : BitVec 32))
        let i3043 ← pure (i3040 ^^^ i3042)
        let i3044 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i3045 ← Zig.callR (math_rotr__anon_40479be1b309 i3044 (25 : BitVec 32))
        let i3046 ← pure (i3043 ^^^ i3045)
        let i3047 ← pure (Zig.addWrap i3038 i3046)
        let i3048 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i3049 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i3050 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i3051 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i3052 ← pure (i3050 ^^^ i3051)
        let i3053 ← pure (i3049 &&& i3052)
        let i3054 ← pure (i3048 ^^^ i3053)
        let i3055 ← pure (Zig.addWrap i3047 i3054)
        let i3056 ← pure (Zig.addWrap i3055 (1747873779 : BitVec 32))
        let i3057 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (55 : BitVec 64)))
        let i3058 ← pure (Zig.addWrap i3056 i3057)
        let _i3059 ← Zig.store (α := BitVec 32) 4 i3037 i3058
        let i3060 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
        let i3061 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i3062 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i3063 ← pure (Zig.addWrap i3061 i3062)
        let _i3064 ← Zig.store (α := BitVec 32) 4 i3060 i3063
        let i3065 ← pure i144
        let i3066 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i3067 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i3068 ← Zig.callR (math_rotr__anon_40479be1b309 i3067 (2 : BitVec 32))
        let i3069 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i3070 ← Zig.callR (math_rotr__anon_40479be1b309 i3069 (13 : BitVec 32))
        let i3071 ← pure (i3068 ^^^ i3070)
        let i3072 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i3073 ← Zig.callR (math_rotr__anon_40479be1b309 i3072 (22 : BitVec 32))
        let i3074 ← pure (i3071 ^^^ i3073)
        let i3075 ← pure (Zig.addWrap i3066 i3074)
        let i3076 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i3077 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i3078 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i3079 ← pure (i3077 ||| i3078)
        let i3080 ← pure (i3076 &&& i3079)
        let i3081 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i3082 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i3083 ← pure (i3081 &&& i3082)
        let i3084 ← pure (i3080 ||| i3083)
        let i3085 ← pure (Zig.addWrap i3075 i3084)
        let _i3086 ← Zig.store (α := BitVec 32) 4 i3065 i3085
        pure .br3036) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br3036 => (do
        match ← ((do
          let i3089 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
          let i3090 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i3091 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i3092 ← Zig.callR (math_rotr__anon_40479be1b309 i3091 (6 : BitVec 32))
          let i3093 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i3094 ← Zig.callR (math_rotr__anon_40479be1b309 i3093 (11 : BitVec 32))
          let i3095 ← pure (i3092 ^^^ i3094)
          let i3096 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i3097 ← Zig.callR (math_rotr__anon_40479be1b309 i3096 (25 : BitVec 32))
          let i3098 ← pure (i3095 ^^^ i3097)
          let i3099 ← pure (Zig.addWrap i3090 i3098)
          let i3100 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i3101 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i3102 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i3103 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i3104 ← pure (i3102 ^^^ i3103)
          let i3105 ← pure (i3101 &&& i3104)
          let i3106 ← pure (i3100 ^^^ i3105)
          let i3107 ← pure (Zig.addWrap i3099 i3106)
          let i3108 ← pure (Zig.addWrap i3107 (1955562222 : BitVec 32))
          let i3109 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (56 : BitVec 64)))
          let i3110 ← Zig.load (BitVec 32) 16 i3109
          let i3111 ← pure (Zig.addWrap i3108 i3110)
          let _i3112 ← Zig.store (α := BitVec 32) 4 i3089 i3111
          let i3113 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
          let i3114 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i3115 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i3116 ← pure (Zig.addWrap i3114 i3115)
          let _i3117 ← Zig.store (α := BitVec 32) 4 i3113 i3116
          let i3118 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
          let i3119 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i3120 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i3121 ← Zig.callR (math_rotr__anon_40479be1b309 i3120 (2 : BitVec 32))
          let i3122 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i3123 ← Zig.callR (math_rotr__anon_40479be1b309 i3122 (13 : BitVec 32))
          let i3124 ← pure (i3121 ^^^ i3123)
          let i3125 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i3126 ← Zig.callR (math_rotr__anon_40479be1b309 i3125 (22 : BitVec 32))
          let i3127 ← pure (i3124 ^^^ i3126)
          let i3128 ← pure (Zig.addWrap i3119 i3127)
          let i3129 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i3130 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i3131 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i3132 ← pure (i3130 ||| i3131)
          let i3133 ← pure (i3129 &&& i3132)
          let i3134 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i3135 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i3136 ← pure (i3134 &&& i3135)
          let i3137 ← pure (i3133 ||| i3136)
          let i3138 ← pure (Zig.addWrap i3128 i3137)
          let _i3139 ← Zig.store (α := BitVec 32) 4 i3118 i3138
          pure .br3088) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br3088 => (do
          match ← ((do
            let i3142 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
            let i3143 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i3144 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i3145 ← Zig.callR (math_rotr__anon_40479be1b309 i3144 (6 : BitVec 32))
            let i3146 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i3147 ← Zig.callR (math_rotr__anon_40479be1b309 i3146 (11 : BitVec 32))
            let i3148 ← pure (i3145 ^^^ i3147)
            let i3149 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i3150 ← Zig.callR (math_rotr__anon_40479be1b309 i3149 (25 : BitVec 32))
            let i3151 ← pure (i3148 ^^^ i3150)
            let i3152 ← pure (Zig.addWrap i3143 i3151)
            let i3153 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i3154 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i3155 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i3156 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i3157 ← pure (i3155 ^^^ i3156)
            let i3158 ← pure (i3154 &&& i3157)
            let i3159 ← pure (i3153 ^^^ i3158)
            let i3160 ← pure (Zig.addWrap i3152 i3159)
            let i3161 ← pure (Zig.addWrap i3160 (2024104815 : BitVec 32))
            let i3162 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (57 : BitVec 64)))
            let i3163 ← pure (Zig.addWrap i3161 i3162)
            let _i3164 ← Zig.store (α := BitVec 32) 4 i3142 i3163
            let i3165 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
            let i3166 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i3167 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i3168 ← pure (Zig.addWrap i3166 i3167)
            let _i3169 ← Zig.store (α := BitVec 32) 4 i3165 i3168
            let i3170 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
            let i3171 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i3172 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i3173 ← Zig.callR (math_rotr__anon_40479be1b309 i3172 (2 : BitVec 32))
            let i3174 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i3175 ← Zig.callR (math_rotr__anon_40479be1b309 i3174 (13 : BitVec 32))
            let i3176 ← pure (i3173 ^^^ i3175)
            let i3177 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i3178 ← Zig.callR (math_rotr__anon_40479be1b309 i3177 (22 : BitVec 32))
            let i3179 ← pure (i3176 ^^^ i3178)
            let i3180 ← pure (Zig.addWrap i3171 i3179)
            let i3181 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i3182 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i3183 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i3184 ← pure (i3182 ||| i3183)
            let i3185 ← pure (i3181 &&& i3184)
            let i3186 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i3187 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i3188 ← pure (i3186 &&& i3187)
            let i3189 ← pure (i3185 ||| i3188)
            let i3190 ← pure (Zig.addWrap i3180 i3189)
            let _i3191 ← Zig.store (α := BitVec 32) 4 i3170 i3190
            pure .br3141) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br3141 => (do
            match ← ((do
              let i3194 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
              let i3195 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i3196 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i3197 ← Zig.callR (math_rotr__anon_40479be1b309 i3196 (6 : BitVec 32))
              let i3198 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i3199 ← Zig.callR (math_rotr__anon_40479be1b309 i3198 (11 : BitVec 32))
              let i3200 ← pure (i3197 ^^^ i3199)
              let i3201 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i3202 ← Zig.callR (math_rotr__anon_40479be1b309 i3201 (25 : BitVec 32))
              let i3203 ← pure (i3200 ^^^ i3202)
              let i3204 ← pure (Zig.addWrap i3195 i3203)
              let i3205 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i3206 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i3207 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i3208 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i3209 ← pure (i3207 ^^^ i3208)
              let i3210 ← pure (i3206 &&& i3209)
              let i3211 ← pure (i3205 ^^^ i3210)
              let i3212 ← pure (Zig.addWrap i3204 i3211)
              let i3213 ← pure (Zig.addWrap i3212 (2227730452 : BitVec 32))
              let i3214 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (58 : BitVec 64)))
              let i3215 ← Zig.load (BitVec 32) 8 i3214
              let i3216 ← pure (Zig.addWrap i3213 i3215)
              let _i3217 ← Zig.store (α := BitVec 32) 4 i3194 i3216
              let i3218 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
              let i3219 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i3220 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i3221 ← pure (Zig.addWrap i3219 i3220)
              let _i3222 ← Zig.store (α := BitVec 32) 4 i3218 i3221
              let i3223 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
              let i3224 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i3225 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i3226 ← Zig.callR (math_rotr__anon_40479be1b309 i3225 (2 : BitVec 32))
              let i3227 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i3228 ← Zig.callR (math_rotr__anon_40479be1b309 i3227 (13 : BitVec 32))
              let i3229 ← pure (i3226 ^^^ i3228)
              let i3230 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i3231 ← Zig.callR (math_rotr__anon_40479be1b309 i3230 (22 : BitVec 32))
              let i3232 ← pure (i3229 ^^^ i3231)
              let i3233 ← pure (Zig.addWrap i3224 i3232)
              let i3234 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i3235 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i3236 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i3237 ← pure (i3235 ||| i3236)
              let i3238 ← pure (i3234 &&& i3237)
              let i3239 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i3240 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i3241 ← pure (i3239 &&& i3240)
              let i3242 ← pure (i3238 ||| i3241)
              let i3243 ← pure (Zig.addWrap i3233 i3242)
              let _i3244 ← Zig.store (α := BitVec 32) 4 i3223 i3243
              pure .br3193) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br3193 => (do
              crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part3246 p0 i2 i144)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2616 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i2617 ← pure i144
    let i2618 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2619 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2620 ← Zig.callR (math_rotr__anon_40479be1b309 i2619 (6 : BitVec 32))
    let i2621 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2622 ← Zig.callR (math_rotr__anon_40479be1b309 i2621 (11 : BitVec 32))
    let i2623 ← pure (i2620 ^^^ i2622)
    let i2624 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2625 ← Zig.callR (math_rotr__anon_40479be1b309 i2624 (25 : BitVec 32))
    let i2626 ← pure (i2623 ^^^ i2625)
    let i2627 ← pure (Zig.addWrap i2618 i2626)
    let i2628 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2629 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2630 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2631 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2632 ← pure (i2630 ^^^ i2631)
    let i2633 ← pure (i2629 &&& i2632)
    let i2634 ← pure (i2628 ^^^ i2633)
    let i2635 ← pure (Zig.addWrap i2627 i2634)
    let i2636 ← pure (Zig.addWrap i2635 (275423344 : BitVec 32))
    let i2637 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (47 : BitVec 64)))
    let i2638 ← pure (Zig.addWrap i2636 i2637)
    let _i2639 ← Zig.store (α := BitVec 32) 4 i2617 i2638
    let i2640 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
    let i2641 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2642 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2643 ← pure (Zig.addWrap i2641 i2642)
    let _i2644 ← Zig.store (α := BitVec 32) 4 i2640 i2643
    let i2645 ← pure i144
    let i2646 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2647 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2648 ← Zig.callR (math_rotr__anon_40479be1b309 i2647 (2 : BitVec 32))
    let i2649 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2650 ← Zig.callR (math_rotr__anon_40479be1b309 i2649 (13 : BitVec 32))
    let i2651 ← pure (i2648 ^^^ i2650)
    let i2652 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2653 ← Zig.callR (math_rotr__anon_40479be1b309 i2652 (22 : BitVec 32))
    let i2654 ← pure (i2651 ^^^ i2653)
    let i2655 ← pure (Zig.addWrap i2646 i2654)
    let i2656 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2657 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2658 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2659 ← pure (i2657 ||| i2658)
    let i2660 ← pure (i2656 &&& i2659)
    let i2661 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2662 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2663 ← pure (i2661 &&& i2662)
    let i2664 ← pure (i2660 ||| i2663)
    let i2665 ← pure (Zig.addWrap i2655 i2664)
    let _i2666 ← Zig.store (α := BitVec 32) 4 i2645 i2665
    pure .br2616) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br2616 => (do
    match ← ((do
      let i2669 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
      let i2670 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2671 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2672 ← Zig.callR (math_rotr__anon_40479be1b309 i2671 (6 : BitVec 32))
      let i2673 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2674 ← Zig.callR (math_rotr__anon_40479be1b309 i2673 (11 : BitVec 32))
      let i2675 ← pure (i2672 ^^^ i2674)
      let i2676 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2677 ← Zig.callR (math_rotr__anon_40479be1b309 i2676 (25 : BitVec 32))
      let i2678 ← pure (i2675 ^^^ i2677)
      let i2679 ← pure (Zig.addWrap i2670 i2678)
      let i2680 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2681 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2682 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i2683 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2684 ← pure (i2682 ^^^ i2683)
      let i2685 ← pure (i2681 &&& i2684)
      let i2686 ← pure (i2680 ^^^ i2685)
      let i2687 ← pure (Zig.addWrap i2679 i2686)
      let i2688 ← pure (Zig.addWrap i2687 (430227734 : BitVec 32))
      let i2689 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (48 : BitVec 64)))
      let i2690 ← Zig.load (BitVec 32) 16 i2689
      let i2691 ← pure (Zig.addWrap i2688 i2690)
      let _i2692 ← Zig.store (α := BitVec 32) 4 i2669 i2691
      let i2693 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
      let i2694 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i2695 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2696 ← pure (Zig.addWrap i2694 i2695)
      let _i2697 ← Zig.store (α := BitVec 32) 4 i2693 i2696
      let i2698 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
      let i2699 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2700 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2701 ← Zig.callR (math_rotr__anon_40479be1b309 i2700 (2 : BitVec 32))
      let i2702 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2703 ← Zig.callR (math_rotr__anon_40479be1b309 i2702 (13 : BitVec 32))
      let i2704 ← pure (i2701 ^^^ i2703)
      let i2705 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2706 ← Zig.callR (math_rotr__anon_40479be1b309 i2705 (22 : BitVec 32))
      let i2707 ← pure (i2704 ^^^ i2706)
      let i2708 ← pure (Zig.addWrap i2699 i2707)
      let i2709 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2710 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2711 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i2712 ← pure (i2710 ||| i2711)
      let i2713 ← pure (i2709 &&& i2712)
      let i2714 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2715 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i2716 ← pure (i2714 &&& i2715)
      let i2717 ← pure (i2713 ||| i2716)
      let i2718 ← pure (Zig.addWrap i2708 i2717)
      let _i2719 ← Zig.store (α := BitVec 32) 4 i2698 i2718
      pure .br2668) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br2668 => (do
      match ← ((do
        let i2722 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
        let i2723 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2724 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2725 ← Zig.callR (math_rotr__anon_40479be1b309 i2724 (6 : BitVec 32))
        let i2726 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2727 ← Zig.callR (math_rotr__anon_40479be1b309 i2726 (11 : BitVec 32))
        let i2728 ← pure (i2725 ^^^ i2727)
        let i2729 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2730 ← Zig.callR (math_rotr__anon_40479be1b309 i2729 (25 : BitVec 32))
        let i2731 ← pure (i2728 ^^^ i2730)
        let i2732 ← pure (Zig.addWrap i2723 i2731)
        let i2733 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i2734 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2735 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i2736 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i2737 ← pure (i2735 ^^^ i2736)
        let i2738 ← pure (i2734 &&& i2737)
        let i2739 ← pure (i2733 ^^^ i2738)
        let i2740 ← pure (Zig.addWrap i2732 i2739)
        let i2741 ← pure (Zig.addWrap i2740 (506948616 : BitVec 32))
        let i2742 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (49 : BitVec 64)))
        let i2743 ← pure (Zig.addWrap i2741 i2742)
        let _i2744 ← Zig.store (α := BitVec 32) 4 i2722 i2743
        let i2745 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
        let i2746 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i2747 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2748 ← pure (Zig.addWrap i2746 i2747)
        let _i2749 ← Zig.store (α := BitVec 32) 4 i2745 i2748
        let i2750 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
        let i2751 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2752 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i2753 ← Zig.callR (math_rotr__anon_40479be1b309 i2752 (2 : BitVec 32))
        let i2754 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i2755 ← Zig.callR (math_rotr__anon_40479be1b309 i2754 (13 : BitVec 32))
        let i2756 ← pure (i2753 ^^^ i2755)
        let i2757 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i2758 ← Zig.callR (math_rotr__anon_40479be1b309 i2757 (22 : BitVec 32))
        let i2759 ← pure (i2756 ^^^ i2758)
        let i2760 ← pure (Zig.addWrap i2751 i2759)
        let i2761 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i2762 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2763 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i2764 ← pure (i2762 ||| i2763)
        let i2765 ← pure (i2761 &&& i2764)
        let i2766 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2767 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i2768 ← pure (i2766 &&& i2767)
        let i2769 ← pure (i2765 ||| i2768)
        let i2770 ← pure (Zig.addWrap i2760 i2769)
        let _i2771 ← Zig.store (α := BitVec 32) 4 i2750 i2770
        pure .br2721) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br2721 => (do
        match ← ((do
          let i2774 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
          let i2775 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2776 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2777 ← Zig.callR (math_rotr__anon_40479be1b309 i2776 (6 : BitVec 32))
          let i2778 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2779 ← Zig.callR (math_rotr__anon_40479be1b309 i2778 (11 : BitVec 32))
          let i2780 ← pure (i2777 ^^^ i2779)
          let i2781 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2782 ← Zig.callR (math_rotr__anon_40479be1b309 i2781 (25 : BitVec 32))
          let i2783 ← pure (i2780 ^^^ i2782)
          let i2784 ← pure (Zig.addWrap i2775 i2783)
          let i2785 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i2786 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2787 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i2788 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i2789 ← pure (i2787 ^^^ i2788)
          let i2790 ← pure (i2786 &&& i2789)
          let i2791 ← pure (i2785 ^^^ i2790)
          let i2792 ← pure (Zig.addWrap i2784 i2791)
          let i2793 ← pure (Zig.addWrap i2792 (659060556 : BitVec 32))
          let i2794 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (50 : BitVec 64)))
          let i2795 ← Zig.load (BitVec 32) 8 i2794
          let i2796 ← pure (Zig.addWrap i2793 i2795)
          let _i2797 ← Zig.store (α := BitVec 32) 4 i2774 i2796
          let i2798 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
          let i2799 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i2800 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2801 ← pure (Zig.addWrap i2799 i2800)
          let _i2802 ← Zig.store (α := BitVec 32) 4 i2798 i2801
          let i2803 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
          let i2804 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2805 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i2806 ← Zig.callR (math_rotr__anon_40479be1b309 i2805 (2 : BitVec 32))
          let i2807 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i2808 ← Zig.callR (math_rotr__anon_40479be1b309 i2807 (13 : BitVec 32))
          let i2809 ← pure (i2806 ^^^ i2808)
          let i2810 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i2811 ← Zig.callR (math_rotr__anon_40479be1b309 i2810 (22 : BitVec 32))
          let i2812 ← pure (i2809 ^^^ i2811)
          let i2813 ← pure (Zig.addWrap i2804 i2812)
          let i2814 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i2815 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2816 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i2817 ← pure (i2815 ||| i2816)
          let i2818 ← pure (i2814 &&& i2817)
          let i2819 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2820 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i2821 ← pure (i2819 &&& i2820)
          let i2822 ← pure (i2818 ||| i2821)
          let i2823 ← pure (Zig.addWrap i2813 i2822)
          let _i2824 ← Zig.store (α := BitVec 32) 4 i2803 i2823
          pure .br2773) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br2773 => (do
          match ← ((do
            let i2827 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
            let i2828 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2829 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2830 ← Zig.callR (math_rotr__anon_40479be1b309 i2829 (6 : BitVec 32))
            let i2831 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2832 ← Zig.callR (math_rotr__anon_40479be1b309 i2831 (11 : BitVec 32))
            let i2833 ← pure (i2830 ^^^ i2832)
            let i2834 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2835 ← Zig.callR (math_rotr__anon_40479be1b309 i2834 (25 : BitVec 32))
            let i2836 ← pure (i2833 ^^^ i2835)
            let i2837 ← pure (Zig.addWrap i2828 i2836)
            let i2838 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i2839 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2840 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i2841 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i2842 ← pure (i2840 ^^^ i2841)
            let i2843 ← pure (i2839 &&& i2842)
            let i2844 ← pure (i2838 ^^^ i2843)
            let i2845 ← pure (Zig.addWrap i2837 i2844)
            let i2846 ← pure (Zig.addWrap i2845 (883997877 : BitVec 32))
            let i2847 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (51 : BitVec 64)))
            let i2848 ← pure (Zig.addWrap i2846 i2847)
            let _i2849 ← Zig.store (α := BitVec 32) 4 i2827 i2848
            let i2850 ← pure i144
            let i2851 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i2852 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2853 ← pure (Zig.addWrap i2851 i2852)
            let _i2854 ← Zig.store (α := BitVec 32) 4 i2850 i2853
            let i2855 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
            let i2856 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2857 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i2858 ← Zig.callR (math_rotr__anon_40479be1b309 i2857 (2 : BitVec 32))
            let i2859 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i2860 ← Zig.callR (math_rotr__anon_40479be1b309 i2859 (13 : BitVec 32))
            let i2861 ← pure (i2858 ^^^ i2860)
            let i2862 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i2863 ← Zig.callR (math_rotr__anon_40479be1b309 i2862 (22 : BitVec 32))
            let i2864 ← pure (i2861 ^^^ i2863)
            let i2865 ← pure (Zig.addWrap i2856 i2864)
            let i2866 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i2867 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2868 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i2869 ← pure (i2867 ||| i2868)
            let i2870 ← pure (i2866 &&& i2869)
            let i2871 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2872 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i2873 ← pure (i2871 &&& i2872)
            let i2874 ← pure (i2870 ||| i2873)
            let i2875 ← pure (Zig.addWrap i2865 i2874)
            let _i2876 ← Zig.store (α := BitVec 32) 4 i2855 i2875
            pure .br2826) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br2826 => (do
            match ← ((do
              let i2879 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
              let i2880 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2881 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i2882 ← Zig.callR (math_rotr__anon_40479be1b309 i2881 (6 : BitVec 32))
              let i2883 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i2884 ← Zig.callR (math_rotr__anon_40479be1b309 i2883 (11 : BitVec 32))
              let i2885 ← pure (i2882 ^^^ i2884)
              let i2886 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i2887 ← Zig.callR (math_rotr__anon_40479be1b309 i2886 (25 : BitVec 32))
              let i2888 ← pure (i2885 ^^^ i2887)
              let i2889 ← pure (Zig.addWrap i2880 i2888)
              let i2890 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i2891 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i2892 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i2893 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i2894 ← pure (i2892 ^^^ i2893)
              let i2895 ← pure (i2891 &&& i2894)
              let i2896 ← pure (i2890 ^^^ i2895)
              let i2897 ← pure (Zig.addWrap i2889 i2896)
              let i2898 ← pure (Zig.addWrap i2897 (958139571 : BitVec 32))
              let i2899 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (52 : BitVec 64)))
              let i2900 ← Zig.load (BitVec 32) 16 i2899
              let i2901 ← pure (Zig.addWrap i2898 i2900)
              let _i2902 ← Zig.store (α := BitVec 32) 4 i2879 i2901
              let i2903 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
              let i2904 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i2905 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2906 ← pure (Zig.addWrap i2904 i2905)
              let _i2907 ← Zig.store (α := BitVec 32) 4 i2903 i2906
              let i2908 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
              let i2909 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2910 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i2911 ← Zig.callR (math_rotr__anon_40479be1b309 i2910 (2 : BitVec 32))
              let i2912 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i2913 ← Zig.callR (math_rotr__anon_40479be1b309 i2912 (13 : BitVec 32))
              let i2914 ← pure (i2911 ^^^ i2913)
              let i2915 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i2916 ← Zig.callR (math_rotr__anon_40479be1b309 i2915 (22 : BitVec 32))
              let i2917 ← pure (i2914 ^^^ i2916)
              let i2918 ← pure (Zig.addWrap i2909 i2917)
              let i2919 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i2920 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2921 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i2922 ← pure (i2920 ||| i2921)
              let i2923 ← pure (i2919 &&& i2922)
              let i2924 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2925 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i2926 ← pure (i2924 &&& i2925)
              let i2927 ← pure (i2923 ||| i2926)
              let i2928 ← pure (Zig.addWrap i2918 i2927)
              let _i2929 ← Zig.store (α := BitVec 32) 4 i2908 i2928
              pure .br2878) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br2878 => (do
              crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2931 p0 i2 i144)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2353 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i2354 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
    let i2355 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2356 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2357 ← Zig.callR (math_rotr__anon_40479be1b309 i2356 (6 : BitVec 32))
    let i2358 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2359 ← Zig.callR (math_rotr__anon_40479be1b309 i2358 (11 : BitVec 32))
    let i2360 ← pure (i2357 ^^^ i2359)
    let i2361 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2362 ← Zig.callR (math_rotr__anon_40479be1b309 i2361 (25 : BitVec 32))
    let i2363 ← pure (i2360 ^^^ i2362)
    let i2364 ← pure (Zig.addWrap i2355 i2363)
    let i2365 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2366 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2367 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2368 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2369 ← pure (i2367 ^^^ i2368)
    let i2370 ← pure (i2366 &&& i2369)
    let i2371 ← pure (i2365 ^^^ i2370)
    let i2372 ← pure (Zig.addWrap i2364 i2371)
    let i2373 ← pure (Zig.addWrap i2372 (3259730800 : BitVec 32))
    let i2374 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (42 : BitVec 64)))
    let i2375 ← Zig.load (BitVec 32) 8 i2374
    let i2376 ← pure (Zig.addWrap i2373 i2375)
    let _i2377 ← Zig.store (α := BitVec 32) 4 i2354 i2376
    let i2378 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
    let i2379 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2380 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2381 ← pure (Zig.addWrap i2379 i2380)
    let _i2382 ← Zig.store (α := BitVec 32) 4 i2378 i2381
    let i2383 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
    let i2384 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2385 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2386 ← Zig.callR (math_rotr__anon_40479be1b309 i2385 (2 : BitVec 32))
    let i2387 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2388 ← Zig.callR (math_rotr__anon_40479be1b309 i2387 (13 : BitVec 32))
    let i2389 ← pure (i2386 ^^^ i2388)
    let i2390 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2391 ← Zig.callR (math_rotr__anon_40479be1b309 i2390 (22 : BitVec 32))
    let i2392 ← pure (i2389 ^^^ i2391)
    let i2393 ← pure (Zig.addWrap i2384 i2392)
    let i2394 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2395 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2396 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2397 ← pure (i2395 ||| i2396)
    let i2398 ← pure (i2394 &&& i2397)
    let i2399 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2400 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2401 ← pure (i2399 &&& i2400)
    let i2402 ← pure (i2398 ||| i2401)
    let i2403 ← pure (Zig.addWrap i2393 i2402)
    let _i2404 ← Zig.store (α := BitVec 32) 4 i2383 i2403
    pure .br2353) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br2353 => (do
    match ← ((do
      let i2407 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
      let i2408 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2409 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2410 ← Zig.callR (math_rotr__anon_40479be1b309 i2409 (6 : BitVec 32))
      let i2411 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2412 ← Zig.callR (math_rotr__anon_40479be1b309 i2411 (11 : BitVec 32))
      let i2413 ← pure (i2410 ^^^ i2412)
      let i2414 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2415 ← Zig.callR (math_rotr__anon_40479be1b309 i2414 (25 : BitVec 32))
      let i2416 ← pure (i2413 ^^^ i2415)
      let i2417 ← pure (Zig.addWrap i2408 i2416)
      let i2418 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i2419 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2420 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i2421 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i2422 ← pure (i2420 ^^^ i2421)
      let i2423 ← pure (i2419 &&& i2422)
      let i2424 ← pure (i2418 ^^^ i2423)
      let i2425 ← pure (Zig.addWrap i2417 i2424)
      let i2426 ← pure (Zig.addWrap i2425 (3345764771 : BitVec 32))
      let i2427 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (43 : BitVec 64)))
      let i2428 ← pure (Zig.addWrap i2426 i2427)
      let _i2429 ← Zig.store (α := BitVec 32) 4 i2407 i2428
      let i2430 ← pure i144
      let i2431 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2432 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2433 ← pure (Zig.addWrap i2431 i2432)
      let _i2434 ← Zig.store (α := BitVec 32) 4 i2430 i2433
      let i2435 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
      let i2436 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2437 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i2438 ← Zig.callR (math_rotr__anon_40479be1b309 i2437 (2 : BitVec 32))
      let i2439 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i2440 ← Zig.callR (math_rotr__anon_40479be1b309 i2439 (13 : BitVec 32))
      let i2441 ← pure (i2438 ^^^ i2440)
      let i2442 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i2443 ← Zig.callR (math_rotr__anon_40479be1b309 i2442 (22 : BitVec 32))
      let i2444 ← pure (i2441 ^^^ i2443)
      let i2445 ← pure (Zig.addWrap i2436 i2444)
      let i2446 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i2447 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2448 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2449 ← pure (i2447 ||| i2448)
      let i2450 ← pure (i2446 &&& i2449)
      let i2451 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2452 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2453 ← pure (i2451 &&& i2452)
      let i2454 ← pure (i2450 ||| i2453)
      let i2455 ← pure (Zig.addWrap i2445 i2454)
      let _i2456 ← Zig.store (α := BitVec 32) 4 i2435 i2455
      pure .br2406) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br2406 => (do
      match ← ((do
        let i2459 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
        let i2460 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2461 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2462 ← Zig.callR (math_rotr__anon_40479be1b309 i2461 (6 : BitVec 32))
        let i2463 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2464 ← Zig.callR (math_rotr__anon_40479be1b309 i2463 (11 : BitVec 32))
        let i2465 ← pure (i2462 ^^^ i2464)
        let i2466 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2467 ← Zig.callR (math_rotr__anon_40479be1b309 i2466 (25 : BitVec 32))
        let i2468 ← pure (i2465 ^^^ i2467)
        let i2469 ← pure (Zig.addWrap i2460 i2468)
        let i2470 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i2471 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2472 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i2473 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i2474 ← pure (i2472 ^^^ i2473)
        let i2475 ← pure (i2471 &&& i2474)
        let i2476 ← pure (i2470 ^^^ i2475)
        let i2477 ← pure (Zig.addWrap i2469 i2476)
        let i2478 ← pure (Zig.addWrap i2477 (3516065817 : BitVec 32))
        let i2479 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (44 : BitVec 64)))
        let i2480 ← Zig.load (BitVec 32) 16 i2479
        let i2481 ← pure (Zig.addWrap i2478 i2480)
        let _i2482 ← Zig.store (α := BitVec 32) 4 i2459 i2481
        let i2483 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
        let i2484 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i2485 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2486 ← pure (Zig.addWrap i2484 i2485)
        let _i2487 ← Zig.store (α := BitVec 32) 4 i2483 i2486
        let i2488 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
        let i2489 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2490 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i2491 ← Zig.callR (math_rotr__anon_40479be1b309 i2490 (2 : BitVec 32))
        let i2492 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i2493 ← Zig.callR (math_rotr__anon_40479be1b309 i2492 (13 : BitVec 32))
        let i2494 ← pure (i2491 ^^^ i2493)
        let i2495 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i2496 ← Zig.callR (math_rotr__anon_40479be1b309 i2495 (22 : BitVec 32))
        let i2497 ← pure (i2494 ^^^ i2496)
        let i2498 ← pure (Zig.addWrap i2489 i2497)
        let i2499 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i2500 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i2501 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2502 ← pure (i2500 ||| i2501)
        let i2503 ← pure (i2499 &&& i2502)
        let i2504 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i2505 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2506 ← pure (i2504 &&& i2505)
        let i2507 ← pure (i2503 ||| i2506)
        let i2508 ← pure (Zig.addWrap i2498 i2507)
        let _i2509 ← Zig.store (α := BitVec 32) 4 i2488 i2508
        pure .br2458) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br2458 => (do
        match ← ((do
          let i2512 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
          let i2513 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2514 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2515 ← Zig.callR (math_rotr__anon_40479be1b309 i2514 (6 : BitVec 32))
          let i2516 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2517 ← Zig.callR (math_rotr__anon_40479be1b309 i2516 (11 : BitVec 32))
          let i2518 ← pure (i2515 ^^^ i2517)
          let i2519 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2520 ← Zig.callR (math_rotr__anon_40479be1b309 i2519 (25 : BitVec 32))
          let i2521 ← pure (i2518 ^^^ i2520)
          let i2522 ← pure (Zig.addWrap i2513 i2521)
          let i2523 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i2524 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2525 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i2526 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i2527 ← pure (i2525 ^^^ i2526)
          let i2528 ← pure (i2524 &&& i2527)
          let i2529 ← pure (i2523 ^^^ i2528)
          let i2530 ← pure (Zig.addWrap i2522 i2529)
          let i2531 ← pure (Zig.addWrap i2530 (3600352804 : BitVec 32))
          let i2532 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (45 : BitVec 64)))
          let i2533 ← pure (Zig.addWrap i2531 i2532)
          let _i2534 ← Zig.store (α := BitVec 32) 4 i2512 i2533
          let i2535 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
          let i2536 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i2537 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2538 ← pure (Zig.addWrap i2536 i2537)
          let _i2539 ← Zig.store (α := BitVec 32) 4 i2535 i2538
          let i2540 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
          let i2541 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2542 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i2543 ← Zig.callR (math_rotr__anon_40479be1b309 i2542 (2 : BitVec 32))
          let i2544 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i2545 ← Zig.callR (math_rotr__anon_40479be1b309 i2544 (13 : BitVec 32))
          let i2546 ← pure (i2543 ^^^ i2545)
          let i2547 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i2548 ← Zig.callR (math_rotr__anon_40479be1b309 i2547 (22 : BitVec 32))
          let i2549 ← pure (i2546 ^^^ i2548)
          let i2550 ← pure (Zig.addWrap i2541 i2549)
          let i2551 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i2552 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i2553 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2554 ← pure (i2552 ||| i2553)
          let i2555 ← pure (i2551 &&& i2554)
          let i2556 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i2557 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2558 ← pure (i2556 &&& i2557)
          let i2559 ← pure (i2555 ||| i2558)
          let i2560 ← pure (Zig.addWrap i2550 i2559)
          let _i2561 ← Zig.store (α := BitVec 32) 4 i2540 i2560
          pure .br2511) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br2511 => (do
          match ← ((do
            let i2564 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
            let i2565 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2566 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2567 ← Zig.callR (math_rotr__anon_40479be1b309 i2566 (6 : BitVec 32))
            let i2568 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2569 ← Zig.callR (math_rotr__anon_40479be1b309 i2568 (11 : BitVec 32))
            let i2570 ← pure (i2567 ^^^ i2569)
            let i2571 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2572 ← Zig.callR (math_rotr__anon_40479be1b309 i2571 (25 : BitVec 32))
            let i2573 ← pure (i2570 ^^^ i2572)
            let i2574 ← pure (Zig.addWrap i2565 i2573)
            let i2575 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i2576 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2577 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i2578 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i2579 ← pure (i2577 ^^^ i2578)
            let i2580 ← pure (i2576 &&& i2579)
            let i2581 ← pure (i2575 ^^^ i2580)
            let i2582 ← pure (Zig.addWrap i2574 i2581)
            let i2583 ← pure (Zig.addWrap i2582 (4094571909 : BitVec 32))
            let i2584 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (46 : BitVec 64)))
            let i2585 ← Zig.load (BitVec 32) 8 i2584
            let i2586 ← pure (Zig.addWrap i2583 i2585)
            let _i2587 ← Zig.store (α := BitVec 32) 4 i2564 i2586
            let i2588 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
            let i2589 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i2590 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2591 ← pure (Zig.addWrap i2589 i2590)
            let _i2592 ← Zig.store (α := BitVec 32) 4 i2588 i2591
            let i2593 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
            let i2594 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2595 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i2596 ← Zig.callR (math_rotr__anon_40479be1b309 i2595 (2 : BitVec 32))
            let i2597 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i2598 ← Zig.callR (math_rotr__anon_40479be1b309 i2597 (13 : BitVec 32))
            let i2599 ← pure (i2596 ^^^ i2598)
            let i2600 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i2601 ← Zig.callR (math_rotr__anon_40479be1b309 i2600 (22 : BitVec 32))
            let i2602 ← pure (i2599 ^^^ i2601)
            let i2603 ← pure (Zig.addWrap i2594 i2602)
            let i2604 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i2605 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i2606 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2607 ← pure (i2605 ||| i2606)
            let i2608 ← pure (i2604 &&& i2607)
            let i2609 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i2610 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2611 ← pure (i2609 &&& i2610)
            let i2612 ← pure (i2608 ||| i2611)
            let i2613 ← pure (Zig.addWrap i2603 i2612)
            let _i2614 ← Zig.store (α := BitVec 32) 4 i2593 i2613
            pure .br2563) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br2563 => (do
            crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2616 p0 i2 i144)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2038 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i2039 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
    let i2040 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2041 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2042 ← Zig.callR (math_rotr__anon_40479be1b309 i2041 (6 : BitVec 32))
    let i2043 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2044 ← Zig.callR (math_rotr__anon_40479be1b309 i2043 (11 : BitVec 32))
    let i2045 ← pure (i2042 ^^^ i2044)
    let i2046 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2047 ← Zig.callR (math_rotr__anon_40479be1b309 i2046 (25 : BitVec 32))
    let i2048 ← pure (i2045 ^^^ i2047)
    let i2049 ← pure (Zig.addWrap i2040 i2048)
    let i2050 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2051 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i2052 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i2053 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i2054 ← pure (i2052 ^^^ i2053)
    let i2055 ← pure (i2051 &&& i2054)
    let i2056 ← pure (i2050 ^^^ i2055)
    let i2057 ← pure (Zig.addWrap i2049 i2056)
    let i2058 ← pure (Zig.addWrap i2057 (1695183700 : BitVec 32))
    let i2059 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (36 : BitVec 64)))
    let i2060 ← Zig.load (BitVec 32) 16 i2059
    let i2061 ← pure (Zig.addWrap i2058 i2060)
    let _i2062 ← Zig.store (α := BitVec 32) 4 i2039 i2061
    let i2063 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
    let i2064 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i2065 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2066 ← pure (Zig.addWrap i2064 i2065)
    let _i2067 ← Zig.store (α := BitVec 32) 4 i2063 i2066
    let i2068 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
    let i2069 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i2070 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2071 ← Zig.callR (math_rotr__anon_40479be1b309 i2070 (2 : BitVec 32))
    let i2072 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2073 ← Zig.callR (math_rotr__anon_40479be1b309 i2072 (13 : BitVec 32))
    let i2074 ← pure (i2071 ^^^ i2073)
    let i2075 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2076 ← Zig.callR (math_rotr__anon_40479be1b309 i2075 (22 : BitVec 32))
    let i2077 ← pure (i2074 ^^^ i2076)
    let i2078 ← pure (Zig.addWrap i2069 i2077)
    let i2079 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i2080 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2081 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2082 ← pure (i2080 ||| i2081)
    let i2083 ← pure (i2079 &&& i2082)
    let i2084 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i2085 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i2086 ← pure (i2084 &&& i2085)
    let i2087 ← pure (i2083 ||| i2086)
    let i2088 ← pure (Zig.addWrap i2078 i2087)
    let _i2089 ← Zig.store (α := BitVec 32) 4 i2068 i2088
    pure .br2038) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br2038 => (do
    match ← ((do
      let i2092 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
      let i2093 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i2094 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2095 ← Zig.callR (math_rotr__anon_40479be1b309 i2094 (6 : BitVec 32))
      let i2096 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2097 ← Zig.callR (math_rotr__anon_40479be1b309 i2096 (11 : BitVec 32))
      let i2098 ← pure (i2095 ^^^ i2097)
      let i2099 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2100 ← Zig.callR (math_rotr__anon_40479be1b309 i2099 (25 : BitVec 32))
      let i2101 ← pure (i2098 ^^^ i2100)
      let i2102 ← pure (Zig.addWrap i2093 i2101)
      let i2103 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2104 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i2105 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i2106 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i2107 ← pure (i2105 ^^^ i2106)
      let i2108 ← pure (i2104 &&& i2107)
      let i2109 ← pure (i2103 ^^^ i2108)
      let i2110 ← pure (Zig.addWrap i2102 i2109)
      let i2111 ← pure (Zig.addWrap i2110 (1986661051 : BitVec 32))
      let i2112 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (37 : BitVec 64)))
      let i2113 ← pure (Zig.addWrap i2111 i2112)
      let _i2114 ← Zig.store (α := BitVec 32) 4 i2092 i2113
      let i2115 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
      let i2116 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i2117 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i2118 ← pure (Zig.addWrap i2116 i2117)
      let _i2119 ← Zig.store (α := BitVec 32) 4 i2115 i2118
      let i2120 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
      let i2121 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i2122 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i2123 ← Zig.callR (math_rotr__anon_40479be1b309 i2122 (2 : BitVec 32))
      let i2124 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i2125 ← Zig.callR (math_rotr__anon_40479be1b309 i2124 (13 : BitVec 32))
      let i2126 ← pure (i2123 ^^^ i2125)
      let i2127 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i2128 ← Zig.callR (math_rotr__anon_40479be1b309 i2127 (22 : BitVec 32))
      let i2129 ← pure (i2126 ^^^ i2128)
      let i2130 ← pure (Zig.addWrap i2121 i2129)
      let i2131 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i2132 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2133 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i2134 ← pure (i2132 ||| i2133)
      let i2135 ← pure (i2131 &&& i2134)
      let i2136 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i2137 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i2138 ← pure (i2136 &&& i2137)
      let i2139 ← pure (i2135 ||| i2138)
      let i2140 ← pure (Zig.addWrap i2130 i2139)
      let _i2141 ← Zig.store (α := BitVec 32) 4 i2120 i2140
      pure .br2091) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br2091 => (do
      match ← ((do
        let i2144 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
        let i2145 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i2146 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2147 ← Zig.callR (math_rotr__anon_40479be1b309 i2146 (6 : BitVec 32))
        let i2148 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2149 ← Zig.callR (math_rotr__anon_40479be1b309 i2148 (11 : BitVec 32))
        let i2150 ← pure (i2147 ^^^ i2149)
        let i2151 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2152 ← Zig.callR (math_rotr__anon_40479be1b309 i2151 (25 : BitVec 32))
        let i2153 ← pure (i2150 ^^^ i2152)
        let i2154 ← pure (Zig.addWrap i2145 i2153)
        let i2155 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2156 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i2157 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i2158 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i2159 ← pure (i2157 ^^^ i2158)
        let i2160 ← pure (i2156 &&& i2159)
        let i2161 ← pure (i2155 ^^^ i2160)
        let i2162 ← pure (Zig.addWrap i2154 i2161)
        let i2163 ← pure (Zig.addWrap i2162 (2177026350 : BitVec 32))
        let i2164 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (38 : BitVec 64)))
        let i2165 ← Zig.load (BitVec 32) 8 i2164
        let i2166 ← pure (Zig.addWrap i2163 i2165)
        let _i2167 ← Zig.store (α := BitVec 32) 4 i2144 i2166
        let i2168 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
        let i2169 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i2170 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i2171 ← pure (Zig.addWrap i2169 i2170)
        let _i2172 ← Zig.store (α := BitVec 32) 4 i2168 i2171
        let i2173 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
        let i2174 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i2175 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i2176 ← Zig.callR (math_rotr__anon_40479be1b309 i2175 (2 : BitVec 32))
        let i2177 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i2178 ← Zig.callR (math_rotr__anon_40479be1b309 i2177 (13 : BitVec 32))
        let i2179 ← pure (i2176 ^^^ i2178)
        let i2180 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i2181 ← Zig.callR (math_rotr__anon_40479be1b309 i2180 (22 : BitVec 32))
        let i2182 ← pure (i2179 ^^^ i2181)
        let i2183 ← pure (Zig.addWrap i2174 i2182)
        let i2184 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i2185 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2186 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i2187 ← pure (i2185 ||| i2186)
        let i2188 ← pure (i2184 &&& i2187)
        let i2189 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i2190 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i2191 ← pure (i2189 &&& i2190)
        let i2192 ← pure (i2188 ||| i2191)
        let i2193 ← pure (Zig.addWrap i2183 i2192)
        let _i2194 ← Zig.store (α := BitVec 32) 4 i2173 i2193
        pure .br2143) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br2143 => (do
        match ← ((do
          let i2197 ← pure i144
          let i2198 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i2199 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2200 ← Zig.callR (math_rotr__anon_40479be1b309 i2199 (6 : BitVec 32))
          let i2201 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2202 ← Zig.callR (math_rotr__anon_40479be1b309 i2201 (11 : BitVec 32))
          let i2203 ← pure (i2200 ^^^ i2202)
          let i2204 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2205 ← Zig.callR (math_rotr__anon_40479be1b309 i2204 (25 : BitVec 32))
          let i2206 ← pure (i2203 ^^^ i2205)
          let i2207 ← pure (Zig.addWrap i2198 i2206)
          let i2208 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2209 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i2210 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i2211 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i2212 ← pure (i2210 ^^^ i2211)
          let i2213 ← pure (i2209 &&& i2212)
          let i2214 ← pure (i2208 ^^^ i2213)
          let i2215 ← pure (Zig.addWrap i2207 i2214)
          let i2216 ← pure (Zig.addWrap i2215 (2456956037 : BitVec 32))
          let i2217 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (39 : BitVec 64)))
          let i2218 ← pure (Zig.addWrap i2216 i2217)
          let _i2219 ← Zig.store (α := BitVec 32) 4 i2197 i2218
          let i2220 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
          let i2221 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i2222 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i2223 ← pure (Zig.addWrap i2221 i2222)
          let _i2224 ← Zig.store (α := BitVec 32) 4 i2220 i2223
          let i2225 ← pure i144
          let i2226 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i2227 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i2228 ← Zig.callR (math_rotr__anon_40479be1b309 i2227 (2 : BitVec 32))
          let i2229 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i2230 ← Zig.callR (math_rotr__anon_40479be1b309 i2229 (13 : BitVec 32))
          let i2231 ← pure (i2228 ^^^ i2230)
          let i2232 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i2233 ← Zig.callR (math_rotr__anon_40479be1b309 i2232 (22 : BitVec 32))
          let i2234 ← pure (i2231 ^^^ i2233)
          let i2235 ← pure (Zig.addWrap i2226 i2234)
          let i2236 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i2237 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2238 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i2239 ← pure (i2237 ||| i2238)
          let i2240 ← pure (i2236 &&& i2239)
          let i2241 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i2242 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i2243 ← pure (i2241 &&& i2242)
          let i2244 ← pure (i2240 ||| i2243)
          let i2245 ← pure (Zig.addWrap i2235 i2244)
          let _i2246 ← Zig.store (α := BitVec 32) 4 i2225 i2245
          pure .br2196) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br2196 => (do
          match ← ((do
            let i2249 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
            let i2250 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i2251 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2252 ← Zig.callR (math_rotr__anon_40479be1b309 i2251 (6 : BitVec 32))
            let i2253 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2254 ← Zig.callR (math_rotr__anon_40479be1b309 i2253 (11 : BitVec 32))
            let i2255 ← pure (i2252 ^^^ i2254)
            let i2256 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2257 ← Zig.callR (math_rotr__anon_40479be1b309 i2256 (25 : BitVec 32))
            let i2258 ← pure (i2255 ^^^ i2257)
            let i2259 ← pure (Zig.addWrap i2250 i2258)
            let i2260 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2261 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i2262 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i2263 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i2264 ← pure (i2262 ^^^ i2263)
            let i2265 ← pure (i2261 &&& i2264)
            let i2266 ← pure (i2260 ^^^ i2265)
            let i2267 ← pure (Zig.addWrap i2259 i2266)
            let i2268 ← pure (Zig.addWrap i2267 (2730485921 : BitVec 32))
            let i2269 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (40 : BitVec 64)))
            let i2270 ← Zig.load (BitVec 32) 16 i2269
            let i2271 ← pure (Zig.addWrap i2268 i2270)
            let _i2272 ← Zig.store (α := BitVec 32) 4 i2249 i2271
            let i2273 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
            let i2274 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i2275 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i2276 ← pure (Zig.addWrap i2274 i2275)
            let _i2277 ← Zig.store (α := BitVec 32) 4 i2273 i2276
            let i2278 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
            let i2279 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i2280 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i2281 ← Zig.callR (math_rotr__anon_40479be1b309 i2280 (2 : BitVec 32))
            let i2282 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i2283 ← Zig.callR (math_rotr__anon_40479be1b309 i2282 (13 : BitVec 32))
            let i2284 ← pure (i2281 ^^^ i2283)
            let i2285 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i2286 ← Zig.callR (math_rotr__anon_40479be1b309 i2285 (22 : BitVec 32))
            let i2287 ← pure (i2284 ^^^ i2286)
            let i2288 ← pure (Zig.addWrap i2279 i2287)
            let i2289 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i2290 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2291 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i2292 ← pure (i2290 ||| i2291)
            let i2293 ← pure (i2289 &&& i2292)
            let i2294 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i2295 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i2296 ← pure (i2294 &&& i2295)
            let i2297 ← pure (i2293 ||| i2296)
            let i2298 ← pure (Zig.addWrap i2288 i2297)
            let _i2299 ← Zig.store (α := BitVec 32) 4 i2278 i2298
            pure .br2248) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br2248 => (do
            match ← ((do
              let i2302 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
              let i2303 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i2304 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2305 ← Zig.callR (math_rotr__anon_40479be1b309 i2304 (6 : BitVec 32))
              let i2306 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2307 ← Zig.callR (math_rotr__anon_40479be1b309 i2306 (11 : BitVec 32))
              let i2308 ← pure (i2305 ^^^ i2307)
              let i2309 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2310 ← Zig.callR (math_rotr__anon_40479be1b309 i2309 (25 : BitVec 32))
              let i2311 ← pure (i2308 ^^^ i2310)
              let i2312 ← pure (Zig.addWrap i2303 i2311)
              let i2313 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2314 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2315 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i2316 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2317 ← pure (i2315 ^^^ i2316)
              let i2318 ← pure (i2314 &&& i2317)
              let i2319 ← pure (i2313 ^^^ i2318)
              let i2320 ← pure (Zig.addWrap i2312 i2319)
              let i2321 ← pure (Zig.addWrap i2320 (2820302411 : BitVec 32))
              let i2322 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (41 : BitVec 64)))
              let i2323 ← pure (Zig.addWrap i2321 i2322)
              let _i2324 ← Zig.store (α := BitVec 32) 4 i2302 i2323
              let i2325 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
              let i2326 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i2327 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i2328 ← pure (Zig.addWrap i2326 i2327)
              let _i2329 ← Zig.store (α := BitVec 32) 4 i2325 i2328
              let i2330 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
              let i2331 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i2332 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i2333 ← Zig.callR (math_rotr__anon_40479be1b309 i2332 (2 : BitVec 32))
              let i2334 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i2335 ← Zig.callR (math_rotr__anon_40479be1b309 i2334 (13 : BitVec 32))
              let i2336 ← pure (i2333 ^^^ i2335)
              let i2337 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i2338 ← Zig.callR (math_rotr__anon_40479be1b309 i2337 (22 : BitVec 32))
              let i2339 ← pure (i2336 ^^^ i2338)
              let i2340 ← pure (Zig.addWrap i2331 i2339)
              let i2341 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i2342 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i2343 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i2344 ← pure (i2342 ||| i2343)
              let i2345 ← pure (i2341 &&& i2344)
              let i2346 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i2347 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i2348 ← pure (i2346 &&& i2347)
              let i2349 ← pure (i2345 ||| i2348)
              let i2350 ← pure (Zig.addWrap i2340 i2349)
              let _i2351 ← Zig.store (α := BitVec 32) 4 i2330 i2350
              pure .br2301) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br2301 => (do
              crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2353 p0 i2 i144)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1723 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i1724 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
    let i1725 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1726 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1727 ← Zig.callR (math_rotr__anon_40479be1b309 i1726 (6 : BitVec 32))
    let i1728 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1729 ← Zig.callR (math_rotr__anon_40479be1b309 i1728 (11 : BitVec 32))
    let i1730 ← pure (i1727 ^^^ i1729)
    let i1731 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1732 ← Zig.callR (math_rotr__anon_40479be1b309 i1731 (25 : BitVec 32))
    let i1733 ← pure (i1730 ^^^ i1732)
    let i1734 ← pure (Zig.addWrap i1725 i1733)
    let i1735 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i1736 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1737 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i1738 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i1739 ← pure (i1737 ^^^ i1738)
    let i1740 ← pure (i1736 &&& i1739)
    let i1741 ← pure (i1735 ^^^ i1740)
    let i1742 ← pure (Zig.addWrap i1734 i1741)
    let i1743 ← pure (Zig.addWrap i1742 (113926993 : BitVec 32))
    let i1744 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (30 : BitVec 64)))
    let i1745 ← Zig.load (BitVec 32) 8 i1744
    let i1746 ← pure (Zig.addWrap i1743 i1745)
    let _i1747 ← Zig.store (α := BitVec 32) 4 i1724 i1746
    let i1748 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
    let i1749 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i1750 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1751 ← pure (Zig.addWrap i1749 i1750)
    let _i1752 ← Zig.store (α := BitVec 32) 4 i1748 i1751
    let i1753 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
    let i1754 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1755 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i1756 ← Zig.callR (math_rotr__anon_40479be1b309 i1755 (2 : BitVec 32))
    let i1757 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i1758 ← Zig.callR (math_rotr__anon_40479be1b309 i1757 (13 : BitVec 32))
    let i1759 ← pure (i1756 ^^^ i1758)
    let i1760 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i1761 ← Zig.callR (math_rotr__anon_40479be1b309 i1760 (22 : BitVec 32))
    let i1762 ← pure (i1759 ^^^ i1761)
    let i1763 ← pure (Zig.addWrap i1754 i1762)
    let i1764 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i1765 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1766 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i1767 ← pure (i1765 ||| i1766)
    let i1768 ← pure (i1764 &&& i1767)
    let i1769 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1770 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i1771 ← pure (i1769 &&& i1770)
    let i1772 ← pure (i1768 ||| i1771)
    let i1773 ← pure (Zig.addWrap i1763 i1772)
    let _i1774 ← Zig.store (α := BitVec 32) 4 i1753 i1773
    pure .br1723) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br1723 => (do
    match ← ((do
      let i1777 ← pure i144
      let i1778 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1779 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1780 ← Zig.callR (math_rotr__anon_40479be1b309 i1779 (6 : BitVec 32))
      let i1781 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1782 ← Zig.callR (math_rotr__anon_40479be1b309 i1781 (11 : BitVec 32))
      let i1783 ← pure (i1780 ^^^ i1782)
      let i1784 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1785 ← Zig.callR (math_rotr__anon_40479be1b309 i1784 (25 : BitVec 32))
      let i1786 ← pure (i1783 ^^^ i1785)
      let i1787 ← pure (Zig.addWrap i1778 i1786)
      let i1788 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i1789 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1790 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i1791 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i1792 ← pure (i1790 ^^^ i1791)
      let i1793 ← pure (i1789 &&& i1792)
      let i1794 ← pure (i1788 ^^^ i1793)
      let i1795 ← pure (Zig.addWrap i1787 i1794)
      let i1796 ← pure (Zig.addWrap i1795 (338241895 : BitVec 32))
      let i1797 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (31 : BitVec 64)))
      let i1798 ← pure (Zig.addWrap i1796 i1797)
      let _i1799 ← Zig.store (α := BitVec 32) 4 i1777 i1798
      let i1800 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
      let i1801 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i1802 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1803 ← pure (Zig.addWrap i1801 i1802)
      let _i1804 ← Zig.store (α := BitVec 32) 4 i1800 i1803
      let i1805 ← pure i144
      let i1806 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1807 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i1808 ← Zig.callR (math_rotr__anon_40479be1b309 i1807 (2 : BitVec 32))
      let i1809 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i1810 ← Zig.callR (math_rotr__anon_40479be1b309 i1809 (13 : BitVec 32))
      let i1811 ← pure (i1808 ^^^ i1810)
      let i1812 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i1813 ← Zig.callR (math_rotr__anon_40479be1b309 i1812 (22 : BitVec 32))
      let i1814 ← pure (i1811 ^^^ i1813)
      let i1815 ← pure (Zig.addWrap i1806 i1814)
      let i1816 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i1817 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1818 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i1819 ← pure (i1817 ||| i1818)
      let i1820 ← pure (i1816 &&& i1819)
      let i1821 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1822 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i1823 ← pure (i1821 &&& i1822)
      let i1824 ← pure (i1820 ||| i1823)
      let i1825 ← pure (Zig.addWrap i1815 i1824)
      let _i1826 ← Zig.store (α := BitVec 32) 4 i1805 i1825
      pure .br1776) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br1776 => (do
      match ← ((do
        let i1829 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
        let i1830 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1831 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1832 ← Zig.callR (math_rotr__anon_40479be1b309 i1831 (6 : BitVec 32))
        let i1833 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1834 ← Zig.callR (math_rotr__anon_40479be1b309 i1833 (11 : BitVec 32))
        let i1835 ← pure (i1832 ^^^ i1834)
        let i1836 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1837 ← Zig.callR (math_rotr__anon_40479be1b309 i1836 (25 : BitVec 32))
        let i1838 ← pure (i1835 ^^^ i1837)
        let i1839 ← pure (Zig.addWrap i1830 i1838)
        let i1840 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i1841 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1842 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i1843 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i1844 ← pure (i1842 ^^^ i1843)
        let i1845 ← pure (i1841 &&& i1844)
        let i1846 ← pure (i1840 ^^^ i1845)
        let i1847 ← pure (Zig.addWrap i1839 i1846)
        let i1848 ← pure (Zig.addWrap i1847 (666307205 : BitVec 32))
        let i1849 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (32 : BitVec 64)))
        let i1850 ← Zig.load (BitVec 32) 16 i1849
        let i1851 ← pure (Zig.addWrap i1848 i1850)
        let _i1852 ← Zig.store (α := BitVec 32) 4 i1829 i1851
        let i1853 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
        let i1854 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i1855 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1856 ← pure (Zig.addWrap i1854 i1855)
        let _i1857 ← Zig.store (α := BitVec 32) 4 i1853 i1856
        let i1858 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
        let i1859 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1860 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i1861 ← Zig.callR (math_rotr__anon_40479be1b309 i1860 (2 : BitVec 32))
        let i1862 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i1863 ← Zig.callR (math_rotr__anon_40479be1b309 i1862 (13 : BitVec 32))
        let i1864 ← pure (i1861 ^^^ i1863)
        let i1865 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i1866 ← Zig.callR (math_rotr__anon_40479be1b309 i1865 (22 : BitVec 32))
        let i1867 ← pure (i1864 ^^^ i1866)
        let i1868 ← pure (Zig.addWrap i1859 i1867)
        let i1869 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i1870 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1871 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i1872 ← pure (i1870 ||| i1871)
        let i1873 ← pure (i1869 &&& i1872)
        let i1874 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1875 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i1876 ← pure (i1874 &&& i1875)
        let i1877 ← pure (i1873 ||| i1876)
        let i1878 ← pure (Zig.addWrap i1868 i1877)
        let _i1879 ← Zig.store (α := BitVec 32) 4 i1858 i1878
        pure .br1828) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br1828 => (do
        match ← ((do
          let i1882 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
          let i1883 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1884 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1885 ← Zig.callR (math_rotr__anon_40479be1b309 i1884 (6 : BitVec 32))
          let i1886 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1887 ← Zig.callR (math_rotr__anon_40479be1b309 i1886 (11 : BitVec 32))
          let i1888 ← pure (i1885 ^^^ i1887)
          let i1889 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1890 ← Zig.callR (math_rotr__anon_40479be1b309 i1889 (25 : BitVec 32))
          let i1891 ← pure (i1888 ^^^ i1890)
          let i1892 ← pure (Zig.addWrap i1883 i1891)
          let i1893 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i1894 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1895 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1896 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i1897 ← pure (i1895 ^^^ i1896)
          let i1898 ← pure (i1894 &&& i1897)
          let i1899 ← pure (i1893 ^^^ i1898)
          let i1900 ← pure (Zig.addWrap i1892 i1899)
          let i1901 ← pure (Zig.addWrap i1900 (773529912 : BitVec 32))
          let i1902 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (33 : BitVec 64)))
          let i1903 ← pure (Zig.addWrap i1901 i1902)
          let _i1904 ← Zig.store (α := BitVec 32) 4 i1882 i1903
          let i1905 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
          let i1906 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1907 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1908 ← pure (Zig.addWrap i1906 i1907)
          let _i1909 ← Zig.store (α := BitVec 32) 4 i1905 i1908
          let i1910 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
          let i1911 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1912 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1913 ← Zig.callR (math_rotr__anon_40479be1b309 i1912 (2 : BitVec 32))
          let i1914 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1915 ← Zig.callR (math_rotr__anon_40479be1b309 i1914 (13 : BitVec 32))
          let i1916 ← pure (i1913 ^^^ i1915)
          let i1917 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1918 ← Zig.callR (math_rotr__anon_40479be1b309 i1917 (22 : BitVec 32))
          let i1919 ← pure (i1916 ^^^ i1918)
          let i1920 ← pure (Zig.addWrap i1911 i1919)
          let i1921 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1922 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1923 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1924 ← pure (i1922 ||| i1923)
          let i1925 ← pure (i1921 &&& i1924)
          let i1926 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1927 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1928 ← pure (i1926 &&& i1927)
          let i1929 ← pure (i1925 ||| i1928)
          let i1930 ← pure (Zig.addWrap i1920 i1929)
          let _i1931 ← Zig.store (α := BitVec 32) 4 i1910 i1930
          pure .br1881) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br1881 => (do
          match ← ((do
            let i1934 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
            let i1935 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1936 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1937 ← Zig.callR (math_rotr__anon_40479be1b309 i1936 (6 : BitVec 32))
            let i1938 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1939 ← Zig.callR (math_rotr__anon_40479be1b309 i1938 (11 : BitVec 32))
            let i1940 ← pure (i1937 ^^^ i1939)
            let i1941 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1942 ← Zig.callR (math_rotr__anon_40479be1b309 i1941 (25 : BitVec 32))
            let i1943 ← pure (i1940 ^^^ i1942)
            let i1944 ← pure (Zig.addWrap i1935 i1943)
            let i1945 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i1946 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1947 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1948 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i1949 ← pure (i1947 ^^^ i1948)
            let i1950 ← pure (i1946 &&& i1949)
            let i1951 ← pure (i1945 ^^^ i1950)
            let i1952 ← pure (Zig.addWrap i1944 i1951)
            let i1953 ← pure (Zig.addWrap i1952 (1294757372 : BitVec 32))
            let i1954 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (34 : BitVec 64)))
            let i1955 ← Zig.load (BitVec 32) 8 i1954
            let i1956 ← pure (Zig.addWrap i1953 i1955)
            let _i1957 ← Zig.store (α := BitVec 32) 4 i1934 i1956
            let i1958 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
            let i1959 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1960 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1961 ← pure (Zig.addWrap i1959 i1960)
            let _i1962 ← Zig.store (α := BitVec 32) 4 i1958 i1961
            let i1963 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
            let i1964 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1965 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1966 ← Zig.callR (math_rotr__anon_40479be1b309 i1965 (2 : BitVec 32))
            let i1967 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1968 ← Zig.callR (math_rotr__anon_40479be1b309 i1967 (13 : BitVec 32))
            let i1969 ← pure (i1966 ^^^ i1968)
            let i1970 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1971 ← Zig.callR (math_rotr__anon_40479be1b309 i1970 (22 : BitVec 32))
            let i1972 ← pure (i1969 ^^^ i1971)
            let i1973 ← pure (Zig.addWrap i1964 i1972)
            let i1974 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1975 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1976 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1977 ← pure (i1975 ||| i1976)
            let i1978 ← pure (i1974 &&& i1977)
            let i1979 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1980 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1981 ← pure (i1979 &&& i1980)
            let i1982 ← pure (i1978 ||| i1981)
            let i1983 ← pure (Zig.addWrap i1973 i1982)
            let _i1984 ← Zig.store (α := BitVec 32) 4 i1963 i1983
            pure .br1933) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br1933 => (do
            match ← ((do
              let i1987 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
              let i1988 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i1989 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i1990 ← Zig.callR (math_rotr__anon_40479be1b309 i1989 (6 : BitVec 32))
              let i1991 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i1992 ← Zig.callR (math_rotr__anon_40479be1b309 i1991 (11 : BitVec 32))
              let i1993 ← pure (i1990 ^^^ i1992)
              let i1994 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i1995 ← Zig.callR (math_rotr__anon_40479be1b309 i1994 (25 : BitVec 32))
              let i1996 ← pure (i1993 ^^^ i1995)
              let i1997 ← pure (Zig.addWrap i1988 i1996)
              let i1998 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i1999 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i2000 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i2001 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i2002 ← pure (i2000 ^^^ i2001)
              let i2003 ← pure (i1999 &&& i2002)
              let i2004 ← pure (i1998 ^^^ i2003)
              let i2005 ← pure (Zig.addWrap i1997 i2004)
              let i2006 ← pure (Zig.addWrap i2005 (1396182291 : BitVec 32))
              let i2007 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (35 : BitVec 64)))
              let i2008 ← pure (Zig.addWrap i2006 i2007)
              let _i2009 ← Zig.store (α := BitVec 32) 4 i1987 i2008
              let i2010 ← pure i144
              let i2011 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i2012 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i2013 ← pure (Zig.addWrap i2011 i2012)
              let _i2014 ← Zig.store (α := BitVec 32) 4 i2010 i2013
              let i2015 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
              let i2016 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i2017 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2018 ← Zig.callR (math_rotr__anon_40479be1b309 i2017 (2 : BitVec 32))
              let i2019 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2020 ← Zig.callR (math_rotr__anon_40479be1b309 i2019 (13 : BitVec 32))
              let i2021 ← pure (i2018 ^^^ i2020)
              let i2022 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2023 ← Zig.callR (math_rotr__anon_40479be1b309 i2022 (22 : BitVec 32))
              let i2024 ← pure (i2021 ^^^ i2023)
              let i2025 ← pure (Zig.addWrap i2016 i2024)
              let i2026 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i2027 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i2028 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i2029 ← pure (i2027 ||| i2028)
              let i2030 ← pure (i2026 &&& i2029)
              let i2031 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i2032 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i2033 ← pure (i2031 &&& i2032)
              let i2034 ← pure (i2030 ||| i2033)
              let i2035 ← pure (Zig.addWrap i2025 i2034)
              let _i2036 ← Zig.store (α := BitVec 32) 4 i2015 i2035
              pure .br1986) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br1986 => (do
              crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2038 p0 i2 i144)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1461 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i1462 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
    let i1463 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1464 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1465 ← Zig.callR (math_rotr__anon_40479be1b309 i1464 (6 : BitVec 32))
    let i1466 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1467 ← Zig.callR (math_rotr__anon_40479be1b309 i1466 (11 : BitVec 32))
    let i1468 ← pure (i1465 ^^^ i1467)
    let i1469 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1470 ← Zig.callR (math_rotr__anon_40479be1b309 i1469 (25 : BitVec 32))
    let i1471 ← pure (i1468 ^^^ i1470)
    let i1472 ← pure (Zig.addWrap i1463 i1471)
    let i1473 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i1474 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1475 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i1476 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i1477 ← pure (i1475 ^^^ i1476)
    let i1478 ← pure (i1474 &&& i1477)
    let i1479 ← pure (i1473 ^^^ i1478)
    let i1480 ← pure (Zig.addWrap i1472 i1479)
    let i1481 ← pure (Zig.addWrap i1480 (2821834349 : BitVec 32))
    let i1482 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (25 : BitVec 64)))
    let i1483 ← pure (Zig.addWrap i1481 i1482)
    let _i1484 ← Zig.store (α := BitVec 32) 4 i1462 i1483
    let i1485 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
    let i1486 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i1487 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1488 ← pure (Zig.addWrap i1486 i1487)
    let _i1489 ← Zig.store (α := BitVec 32) 4 i1485 i1488
    let i1490 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
    let i1491 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1492 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i1493 ← Zig.callR (math_rotr__anon_40479be1b309 i1492 (2 : BitVec 32))
    let i1494 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i1495 ← Zig.callR (math_rotr__anon_40479be1b309 i1494 (13 : BitVec 32))
    let i1496 ← pure (i1493 ^^^ i1495)
    let i1497 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i1498 ← Zig.callR (math_rotr__anon_40479be1b309 i1497 (22 : BitVec 32))
    let i1499 ← pure (i1496 ^^^ i1498)
    let i1500 ← pure (Zig.addWrap i1491 i1499)
    let i1501 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i1502 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i1503 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1504 ← pure (i1502 ||| i1503)
    let i1505 ← pure (i1501 &&& i1504)
    let i1506 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i1507 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1508 ← pure (i1506 &&& i1507)
    let i1509 ← pure (i1505 ||| i1508)
    let i1510 ← pure (Zig.addWrap i1500 i1509)
    let _i1511 ← Zig.store (α := BitVec 32) 4 i1490 i1510
    pure .br1461) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br1461 => (do
    match ← ((do
      let i1514 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
      let i1515 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1516 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1517 ← Zig.callR (math_rotr__anon_40479be1b309 i1516 (6 : BitVec 32))
      let i1518 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1519 ← Zig.callR (math_rotr__anon_40479be1b309 i1518 (11 : BitVec 32))
      let i1520 ← pure (i1517 ^^^ i1519)
      let i1521 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1522 ← Zig.callR (math_rotr__anon_40479be1b309 i1521 (25 : BitVec 32))
      let i1523 ← pure (i1520 ^^^ i1522)
      let i1524 ← pure (Zig.addWrap i1515 i1523)
      let i1525 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i1526 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1527 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i1528 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i1529 ← pure (i1527 ^^^ i1528)
      let i1530 ← pure (i1526 &&& i1529)
      let i1531 ← pure (i1525 ^^^ i1530)
      let i1532 ← pure (Zig.addWrap i1524 i1531)
      let i1533 ← pure (Zig.addWrap i1532 (2952996808 : BitVec 32))
      let i1534 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (26 : BitVec 64)))
      let i1535 ← Zig.load (BitVec 32) 8 i1534
      let i1536 ← pure (Zig.addWrap i1533 i1535)
      let _i1537 ← Zig.store (α := BitVec 32) 4 i1514 i1536
      let i1538 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
      let i1539 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i1540 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1541 ← pure (Zig.addWrap i1539 i1540)
      let _i1542 ← Zig.store (α := BitVec 32) 4 i1538 i1541
      let i1543 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
      let i1544 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1545 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i1546 ← Zig.callR (math_rotr__anon_40479be1b309 i1545 (2 : BitVec 32))
      let i1547 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i1548 ← Zig.callR (math_rotr__anon_40479be1b309 i1547 (13 : BitVec 32))
      let i1549 ← pure (i1546 ^^^ i1548)
      let i1550 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i1551 ← Zig.callR (math_rotr__anon_40479be1b309 i1550 (22 : BitVec 32))
      let i1552 ← pure (i1549 ^^^ i1551)
      let i1553 ← pure (Zig.addWrap i1544 i1552)
      let i1554 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i1555 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i1556 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1557 ← pure (i1555 ||| i1556)
      let i1558 ← pure (i1554 &&& i1557)
      let i1559 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i1560 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1561 ← pure (i1559 &&& i1560)
      let i1562 ← pure (i1558 ||| i1561)
      let i1563 ← pure (Zig.addWrap i1553 i1562)
      let _i1564 ← Zig.store (α := BitVec 32) 4 i1543 i1563
      pure .br1513) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br1513 => (do
      match ← ((do
        let i1567 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
        let i1568 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1569 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1570 ← Zig.callR (math_rotr__anon_40479be1b309 i1569 (6 : BitVec 32))
        let i1571 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1572 ← Zig.callR (math_rotr__anon_40479be1b309 i1571 (11 : BitVec 32))
        let i1573 ← pure (i1570 ^^^ i1572)
        let i1574 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1575 ← Zig.callR (math_rotr__anon_40479be1b309 i1574 (25 : BitVec 32))
        let i1576 ← pure (i1573 ^^^ i1575)
        let i1577 ← pure (Zig.addWrap i1568 i1576)
        let i1578 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i1579 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1580 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i1581 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i1582 ← pure (i1580 ^^^ i1581)
        let i1583 ← pure (i1579 &&& i1582)
        let i1584 ← pure (i1578 ^^^ i1583)
        let i1585 ← pure (Zig.addWrap i1577 i1584)
        let i1586 ← pure (Zig.addWrap i1585 (3210313671 : BitVec 32))
        let i1587 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (27 : BitVec 64)))
        let i1588 ← pure (Zig.addWrap i1586 i1587)
        let _i1589 ← Zig.store (α := BitVec 32) 4 i1567 i1588
        let i1590 ← pure i144
        let i1591 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i1592 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1593 ← pure (Zig.addWrap i1591 i1592)
        let _i1594 ← Zig.store (α := BitVec 32) 4 i1590 i1593
        let i1595 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
        let i1596 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1597 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i1598 ← Zig.callR (math_rotr__anon_40479be1b309 i1597 (2 : BitVec 32))
        let i1599 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i1600 ← Zig.callR (math_rotr__anon_40479be1b309 i1599 (13 : BitVec 32))
        let i1601 ← pure (i1598 ^^^ i1600)
        let i1602 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i1603 ← Zig.callR (math_rotr__anon_40479be1b309 i1602 (22 : BitVec 32))
        let i1604 ← pure (i1601 ^^^ i1603)
        let i1605 ← pure (Zig.addWrap i1596 i1604)
        let i1606 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i1607 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i1608 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1609 ← pure (i1607 ||| i1608)
        let i1610 ← pure (i1606 &&& i1609)
        let i1611 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i1612 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1613 ← pure (i1611 &&& i1612)
        let i1614 ← pure (i1610 ||| i1613)
        let i1615 ← pure (Zig.addWrap i1605 i1614)
        let _i1616 ← Zig.store (α := BitVec 32) 4 i1595 i1615
        pure .br1566) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br1566 => (do
        match ← ((do
          let i1619 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
          let i1620 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1621 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1622 ← Zig.callR (math_rotr__anon_40479be1b309 i1621 (6 : BitVec 32))
          let i1623 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1624 ← Zig.callR (math_rotr__anon_40479be1b309 i1623 (11 : BitVec 32))
          let i1625 ← pure (i1622 ^^^ i1624)
          let i1626 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1627 ← Zig.callR (math_rotr__anon_40479be1b309 i1626 (25 : BitVec 32))
          let i1628 ← pure (i1625 ^^^ i1627)
          let i1629 ← pure (Zig.addWrap i1620 i1628)
          let i1630 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1631 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1632 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1633 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1634 ← pure (i1632 ^^^ i1633)
          let i1635 ← pure (i1631 &&& i1634)
          let i1636 ← pure (i1630 ^^^ i1635)
          let i1637 ← pure (Zig.addWrap i1629 i1636)
          let i1638 ← pure (Zig.addWrap i1637 (3336571891 : BitVec 32))
          let i1639 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (28 : BitVec 64)))
          let i1640 ← Zig.load (BitVec 32) 16 i1639
          let i1641 ← pure (Zig.addWrap i1638 i1640)
          let _i1642 ← Zig.store (α := BitVec 32) 4 i1619 i1641
          let i1643 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
          let i1644 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1645 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1646 ← pure (Zig.addWrap i1644 i1645)
          let _i1647 ← Zig.store (α := BitVec 32) 4 i1643 i1646
          let i1648 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
          let i1649 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1650 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1651 ← Zig.callR (math_rotr__anon_40479be1b309 i1650 (2 : BitVec 32))
          let i1652 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1653 ← Zig.callR (math_rotr__anon_40479be1b309 i1652 (13 : BitVec 32))
          let i1654 ← pure (i1651 ^^^ i1653)
          let i1655 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1656 ← Zig.callR (math_rotr__anon_40479be1b309 i1655 (22 : BitVec 32))
          let i1657 ← pure (i1654 ^^^ i1656)
          let i1658 ← pure (Zig.addWrap i1649 i1657)
          let i1659 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1660 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i1661 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1662 ← pure (i1660 ||| i1661)
          let i1663 ← pure (i1659 &&& i1662)
          let i1664 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i1665 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1666 ← pure (i1664 &&& i1665)
          let i1667 ← pure (i1663 ||| i1666)
          let i1668 ← pure (Zig.addWrap i1658 i1667)
          let _i1669 ← Zig.store (α := BitVec 32) 4 i1648 i1668
          pure .br1618) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br1618 => (do
          match ← ((do
            let i1672 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
            let i1673 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1674 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1675 ← Zig.callR (math_rotr__anon_40479be1b309 i1674 (6 : BitVec 32))
            let i1676 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1677 ← Zig.callR (math_rotr__anon_40479be1b309 i1676 (11 : BitVec 32))
            let i1678 ← pure (i1675 ^^^ i1677)
            let i1679 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1680 ← Zig.callR (math_rotr__anon_40479be1b309 i1679 (25 : BitVec 32))
            let i1681 ← pure (i1678 ^^^ i1680)
            let i1682 ← pure (Zig.addWrap i1673 i1681)
            let i1683 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1684 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1685 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1686 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1687 ← pure (i1685 ^^^ i1686)
            let i1688 ← pure (i1684 &&& i1687)
            let i1689 ← pure (i1683 ^^^ i1688)
            let i1690 ← pure (Zig.addWrap i1682 i1689)
            let i1691 ← pure (Zig.addWrap i1690 (3584528711 : BitVec 32))
            let i1692 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (29 : BitVec 64)))
            let i1693 ← pure (Zig.addWrap i1691 i1692)
            let _i1694 ← Zig.store (α := BitVec 32) 4 i1672 i1693
            let i1695 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
            let i1696 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1697 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1698 ← pure (Zig.addWrap i1696 i1697)
            let _i1699 ← Zig.store (α := BitVec 32) 4 i1695 i1698
            let i1700 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
            let i1701 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1702 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1703 ← Zig.callR (math_rotr__anon_40479be1b309 i1702 (2 : BitVec 32))
            let i1704 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1705 ← Zig.callR (math_rotr__anon_40479be1b309 i1704 (13 : BitVec 32))
            let i1706 ← pure (i1703 ^^^ i1705)
            let i1707 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1708 ← Zig.callR (math_rotr__anon_40479be1b309 i1707 (22 : BitVec 32))
            let i1709 ← pure (i1706 ^^^ i1708)
            let i1710 ← pure (Zig.addWrap i1701 i1709)
            let i1711 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1712 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i1713 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1714 ← pure (i1712 ||| i1713)
            let i1715 ← pure (i1711 &&& i1714)
            let i1716 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i1717 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1718 ← pure (i1716 &&& i1717)
            let i1719 ← pure (i1715 ||| i1718)
            let i1720 ← pure (Zig.addWrap i1710 i1719)
            let _i1721 ← Zig.store (α := BitVec 32) 4 i1700 i1720
            pure .br1671) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br1671 => (do
            crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1723 p0 i2 i144)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1146 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i1147 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
    let i1148 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i1149 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1150 ← Zig.callR (math_rotr__anon_40479be1b309 i1149 (6 : BitVec 32))
    let i1151 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1152 ← Zig.callR (math_rotr__anon_40479be1b309 i1151 (11 : BitVec 32))
    let i1153 ← pure (i1150 ^^^ i1152)
    let i1154 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1155 ← Zig.callR (math_rotr__anon_40479be1b309 i1154 (25 : BitVec 32))
    let i1156 ← pure (i1153 ^^^ i1155)
    let i1157 ← pure (Zig.addWrap i1148 i1156)
    let i1158 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1159 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i1160 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i1161 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i1162 ← pure (i1160 ^^^ i1161)
    let i1163 ← pure (i1159 &&& i1162)
    let i1164 ← pure (i1158 ^^^ i1163)
    let i1165 ← pure (Zig.addWrap i1157 i1164)
    let i1166 ← pure (Zig.addWrap i1165 (604807628 : BitVec 32))
    let i1167 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (19 : BitVec 64)))
    let i1168 ← pure (Zig.addWrap i1166 i1167)
    let _i1169 ← Zig.store (α := BitVec 32) 4 i1147 i1168
    let i1170 ← pure i144
    let i1171 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i1172 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i1173 ← pure (Zig.addWrap i1171 i1172)
    let _i1174 ← Zig.store (α := BitVec 32) 4 i1170 i1173
    let i1175 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
    let i1176 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i1177 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i1178 ← Zig.callR (math_rotr__anon_40479be1b309 i1177 (2 : BitVec 32))
    let i1179 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i1180 ← Zig.callR (math_rotr__anon_40479be1b309 i1179 (13 : BitVec 32))
    let i1181 ← pure (i1178 ^^^ i1180)
    let i1182 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i1183 ← Zig.callR (math_rotr__anon_40479be1b309 i1182 (22 : BitVec 32))
    let i1184 ← pure (i1181 ^^^ i1183)
    let i1185 ← pure (Zig.addWrap i1176 i1184)
    let i1186 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i1187 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1188 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i1189 ← pure (i1187 ||| i1188)
    let i1190 ← pure (i1186 &&& i1189)
    let i1191 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i1192 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i1193 ← pure (i1191 &&& i1192)
    let i1194 ← pure (i1190 ||| i1193)
    let i1195 ← pure (Zig.addWrap i1185 i1194)
    let _i1196 ← Zig.store (α := BitVec 32) 4 i1175 i1195
    pure .br1146) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br1146 => (do
    match ← ((do
      let i1199 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
      let i1200 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i1201 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1202 ← Zig.callR (math_rotr__anon_40479be1b309 i1201 (6 : BitVec 32))
      let i1203 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1204 ← Zig.callR (math_rotr__anon_40479be1b309 i1203 (11 : BitVec 32))
      let i1205 ← pure (i1202 ^^^ i1204)
      let i1206 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1207 ← Zig.callR (math_rotr__anon_40479be1b309 i1206 (25 : BitVec 32))
      let i1208 ← pure (i1205 ^^^ i1207)
      let i1209 ← pure (Zig.addWrap i1200 i1208)
      let i1210 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1211 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i1212 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i1213 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i1214 ← pure (i1212 ^^^ i1213)
      let i1215 ← pure (i1211 &&& i1214)
      let i1216 ← pure (i1210 ^^^ i1215)
      let i1217 ← pure (Zig.addWrap i1209 i1216)
      let i1218 ← pure (Zig.addWrap i1217 (770255983 : BitVec 32))
      let i1219 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (20 : BitVec 64)))
      let i1220 ← Zig.load (BitVec 32) 16 i1219
      let i1221 ← pure (Zig.addWrap i1218 i1220)
      let _i1222 ← Zig.store (α := BitVec 32) 4 i1199 i1221
      let i1223 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
      let i1224 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i1225 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i1226 ← pure (Zig.addWrap i1224 i1225)
      let _i1227 ← Zig.store (α := BitVec 32) 4 i1223 i1226
      let i1228 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
      let i1229 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i1230 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i1231 ← Zig.callR (math_rotr__anon_40479be1b309 i1230 (2 : BitVec 32))
      let i1232 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i1233 ← Zig.callR (math_rotr__anon_40479be1b309 i1232 (13 : BitVec 32))
      let i1234 ← pure (i1231 ^^^ i1233)
      let i1235 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i1236 ← Zig.callR (math_rotr__anon_40479be1b309 i1235 (22 : BitVec 32))
      let i1237 ← pure (i1234 ^^^ i1236)
      let i1238 ← pure (Zig.addWrap i1229 i1237)
      let i1239 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i1240 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1241 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i1242 ← pure (i1240 ||| i1241)
      let i1243 ← pure (i1239 &&& i1242)
      let i1244 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i1245 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i1246 ← pure (i1244 &&& i1245)
      let i1247 ← pure (i1243 ||| i1246)
      let i1248 ← pure (Zig.addWrap i1238 i1247)
      let _i1249 ← Zig.store (α := BitVec 32) 4 i1228 i1248
      pure .br1198) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br1198 => (do
      match ← ((do
        let i1252 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
        let i1253 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i1254 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1255 ← Zig.callR (math_rotr__anon_40479be1b309 i1254 (6 : BitVec 32))
        let i1256 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1257 ← Zig.callR (math_rotr__anon_40479be1b309 i1256 (11 : BitVec 32))
        let i1258 ← pure (i1255 ^^^ i1257)
        let i1259 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1260 ← Zig.callR (math_rotr__anon_40479be1b309 i1259 (25 : BitVec 32))
        let i1261 ← pure (i1258 ^^^ i1260)
        let i1262 ← pure (Zig.addWrap i1253 i1261)
        let i1263 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1264 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i1265 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i1266 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i1267 ← pure (i1265 ^^^ i1266)
        let i1268 ← pure (i1264 &&& i1267)
        let i1269 ← pure (i1263 ^^^ i1268)
        let i1270 ← pure (Zig.addWrap i1262 i1269)
        let i1271 ← pure (Zig.addWrap i1270 (1249150122 : BitVec 32))
        let i1272 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (21 : BitVec 64)))
        let i1273 ← pure (Zig.addWrap i1271 i1272)
        let _i1274 ← Zig.store (α := BitVec 32) 4 i1252 i1273
        let i1275 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
        let i1276 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i1277 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i1278 ← pure (Zig.addWrap i1276 i1277)
        let _i1279 ← Zig.store (α := BitVec 32) 4 i1275 i1278
        let i1280 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
        let i1281 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i1282 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i1283 ← Zig.callR (math_rotr__anon_40479be1b309 i1282 (2 : BitVec 32))
        let i1284 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i1285 ← Zig.callR (math_rotr__anon_40479be1b309 i1284 (13 : BitVec 32))
        let i1286 ← pure (i1283 ^^^ i1285)
        let i1287 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i1288 ← Zig.callR (math_rotr__anon_40479be1b309 i1287 (22 : BitVec 32))
        let i1289 ← pure (i1286 ^^^ i1288)
        let i1290 ← pure (Zig.addWrap i1281 i1289)
        let i1291 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i1292 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1293 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i1294 ← pure (i1292 ||| i1293)
        let i1295 ← pure (i1291 &&& i1294)
        let i1296 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i1297 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i1298 ← pure (i1296 &&& i1297)
        let i1299 ← pure (i1295 ||| i1298)
        let i1300 ← pure (Zig.addWrap i1290 i1299)
        let _i1301 ← Zig.store (α := BitVec 32) 4 i1280 i1300
        pure .br1251) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br1251 => (do
        match ← ((do
          let i1304 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
          let i1305 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1306 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1307 ← Zig.callR (math_rotr__anon_40479be1b309 i1306 (6 : BitVec 32))
          let i1308 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1309 ← Zig.callR (math_rotr__anon_40479be1b309 i1308 (11 : BitVec 32))
          let i1310 ← pure (i1307 ^^^ i1309)
          let i1311 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1312 ← Zig.callR (math_rotr__anon_40479be1b309 i1311 (25 : BitVec 32))
          let i1313 ← pure (i1310 ^^^ i1312)
          let i1314 ← pure (Zig.addWrap i1305 i1313)
          let i1315 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1316 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1317 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1318 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1319 ← pure (i1317 ^^^ i1318)
          let i1320 ← pure (i1316 &&& i1319)
          let i1321 ← pure (i1315 ^^^ i1320)
          let i1322 ← pure (Zig.addWrap i1314 i1321)
          let i1323 ← pure (Zig.addWrap i1322 (1555081692 : BitVec 32))
          let i1324 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (22 : BitVec 64)))
          let i1325 ← Zig.load (BitVec 32) 8 i1324
          let i1326 ← pure (Zig.addWrap i1323 i1325)
          let _i1327 ← Zig.store (α := BitVec 32) 4 i1304 i1326
          let i1328 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
          let i1329 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i1330 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1331 ← pure (Zig.addWrap i1329 i1330)
          let _i1332 ← Zig.store (α := BitVec 32) 4 i1328 i1331
          let i1333 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
          let i1334 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1335 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1336 ← Zig.callR (math_rotr__anon_40479be1b309 i1335 (2 : BitVec 32))
          let i1337 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1338 ← Zig.callR (math_rotr__anon_40479be1b309 i1337 (13 : BitVec 32))
          let i1339 ← pure (i1336 ^^^ i1338)
          let i1340 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1341 ← Zig.callR (math_rotr__anon_40479be1b309 i1340 (22 : BitVec 32))
          let i1342 ← pure (i1339 ^^^ i1341)
          let i1343 ← pure (Zig.addWrap i1334 i1342)
          let i1344 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1345 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1346 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1347 ← pure (i1345 ||| i1346)
          let i1348 ← pure (i1344 &&& i1347)
          let i1349 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1350 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1351 ← pure (i1349 &&& i1350)
          let i1352 ← pure (i1348 ||| i1351)
          let i1353 ← pure (Zig.addWrap i1343 i1352)
          let _i1354 ← Zig.store (α := BitVec 32) 4 i1333 i1353
          pure .br1303) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br1303 => (do
          match ← ((do
            let i1357 ← pure i144
            let i1358 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1359 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1360 ← Zig.callR (math_rotr__anon_40479be1b309 i1359 (6 : BitVec 32))
            let i1361 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1362 ← Zig.callR (math_rotr__anon_40479be1b309 i1361 (11 : BitVec 32))
            let i1363 ← pure (i1360 ^^^ i1362)
            let i1364 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1365 ← Zig.callR (math_rotr__anon_40479be1b309 i1364 (25 : BitVec 32))
            let i1366 ← pure (i1363 ^^^ i1365)
            let i1367 ← pure (Zig.addWrap i1358 i1366)
            let i1368 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1369 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1370 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1371 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1372 ← pure (i1370 ^^^ i1371)
            let i1373 ← pure (i1369 &&& i1372)
            let i1374 ← pure (i1368 ^^^ i1373)
            let i1375 ← pure (Zig.addWrap i1367 i1374)
            let i1376 ← pure (Zig.addWrap i1375 (1996064986 : BitVec 32))
            let i1377 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (23 : BitVec 64)))
            let i1378 ← pure (Zig.addWrap i1376 i1377)
            let _i1379 ← Zig.store (α := BitVec 32) 4 i1357 i1378
            let i1380 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
            let i1381 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i1382 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1383 ← pure (Zig.addWrap i1381 i1382)
            let _i1384 ← Zig.store (α := BitVec 32) 4 i1380 i1383
            let i1385 ← pure i144
            let i1386 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1387 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1388 ← Zig.callR (math_rotr__anon_40479be1b309 i1387 (2 : BitVec 32))
            let i1389 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1390 ← Zig.callR (math_rotr__anon_40479be1b309 i1389 (13 : BitVec 32))
            let i1391 ← pure (i1388 ^^^ i1390)
            let i1392 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1393 ← Zig.callR (math_rotr__anon_40479be1b309 i1392 (22 : BitVec 32))
            let i1394 ← pure (i1391 ^^^ i1393)
            let i1395 ← pure (Zig.addWrap i1386 i1394)
            let i1396 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1397 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1398 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1399 ← pure (i1397 ||| i1398)
            let i1400 ← pure (i1396 &&& i1399)
            let i1401 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1402 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1403 ← pure (i1401 &&& i1402)
            let i1404 ← pure (i1400 ||| i1403)
            let i1405 ← pure (Zig.addWrap i1395 i1404)
            let _i1406 ← Zig.store (α := BitVec 32) 4 i1385 i1405
            pure .br1356) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br1356 => (do
            match ← ((do
              let i1409 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
              let i1410 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i1411 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i1412 ← Zig.callR (math_rotr__anon_40479be1b309 i1411 (6 : BitVec 32))
              let i1413 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i1414 ← Zig.callR (math_rotr__anon_40479be1b309 i1413 (11 : BitVec 32))
              let i1415 ← pure (i1412 ^^^ i1414)
              let i1416 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i1417 ← Zig.callR (math_rotr__anon_40479be1b309 i1416 (25 : BitVec 32))
              let i1418 ← pure (i1415 ^^^ i1417)
              let i1419 ← pure (Zig.addWrap i1410 i1418)
              let i1420 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i1421 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i1422 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i1423 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i1424 ← pure (i1422 ^^^ i1423)
              let i1425 ← pure (i1421 &&& i1424)
              let i1426 ← pure (i1420 ^^^ i1425)
              let i1427 ← pure (Zig.addWrap i1419 i1426)
              let i1428 ← pure (Zig.addWrap i1427 (2554220882 : BitVec 32))
              let i1429 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (24 : BitVec 64)))
              let i1430 ← Zig.load (BitVec 32) 16 i1429
              let i1431 ← pure (Zig.addWrap i1428 i1430)
              let _i1432 ← Zig.store (α := BitVec 32) 4 i1409 i1431
              let i1433 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
              let i1434 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i1435 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i1436 ← pure (Zig.addWrap i1434 i1435)
              let _i1437 ← Zig.store (α := BitVec 32) 4 i1433 i1436
              let i1438 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
              let i1439 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i1440 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i1441 ← Zig.callR (math_rotr__anon_40479be1b309 i1440 (2 : BitVec 32))
              let i1442 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i1443 ← Zig.callR (math_rotr__anon_40479be1b309 i1442 (13 : BitVec 32))
              let i1444 ← pure (i1441 ^^^ i1443)
              let i1445 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i1446 ← Zig.callR (math_rotr__anon_40479be1b309 i1445 (22 : BitVec 32))
              let i1447 ← pure (i1444 ^^^ i1446)
              let i1448 ← pure (Zig.addWrap i1439 i1447)
              let i1449 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i1450 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i1451 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i1452 ← pure (i1450 ||| i1451)
              let i1453 ← pure (i1449 &&& i1452)
              let i1454 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i1455 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i1456 ← pure (i1454 &&& i1455)
              let i1457 ← pure (i1453 ||| i1456)
              let i1458 ← pure (Zig.addWrap i1448 i1457)
              let _i1459 ← Zig.store (α := BitVec 32) 4 i1438 i1458
              pure .br1408) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br1408 => (do
              crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1461 p0 i2 i144)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part831 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i832 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
    let i833 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i834 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i835 ← Zig.callR (math_rotr__anon_40479be1b309 i834 (6 : BitVec 32))
    let i836 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i837 ← Zig.callR (math_rotr__anon_40479be1b309 i836 (11 : BitVec 32))
    let i838 ← pure (i835 ^^^ i837)
    let i839 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i840 ← Zig.callR (math_rotr__anon_40479be1b309 i839 (25 : BitVec 32))
    let i841 ← pure (i838 ^^^ i840)
    let i842 ← pure (Zig.addWrap i833 i841)
    let i843 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i844 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i845 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i846 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i847 ← pure (i845 ^^^ i846)
    let i848 ← pure (i844 &&& i847)
    let i849 ← pure (i843 ^^^ i848)
    let i850 ← pure (Zig.addWrap i842 i849)
    let i851 ← pure (Zig.addWrap i850 (2162078206 : BitVec 32))
    let i852 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (13 : BitVec 64)))
    let i853 ← pure (Zig.addWrap i851 i852)
    let _i854 ← Zig.store (α := BitVec 32) 4 i832 i853
    let i855 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
    let i856 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i857 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i858 ← pure (Zig.addWrap i856 i857)
    let _i859 ← Zig.store (α := BitVec 32) 4 i855 i858
    let i860 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
    let i861 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i862 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i863 ← Zig.callR (math_rotr__anon_40479be1b309 i862 (2 : BitVec 32))
    let i864 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i865 ← Zig.callR (math_rotr__anon_40479be1b309 i864 (13 : BitVec 32))
    let i866 ← pure (i863 ^^^ i865)
    let i867 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i868 ← Zig.callR (math_rotr__anon_40479be1b309 i867 (22 : BitVec 32))
    let i869 ← pure (i866 ^^^ i868)
    let i870 ← pure (Zig.addWrap i861 i869)
    let i871 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i872 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i873 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i874 ← pure (i872 ||| i873)
    let i875 ← pure (i871 &&& i874)
    let i876 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i877 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i878 ← pure (i876 &&& i877)
    let i879 ← pure (i875 ||| i878)
    let i880 ← pure (Zig.addWrap i870 i879)
    let _i881 ← Zig.store (α := BitVec 32) 4 i860 i880
    pure .br831) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br831 => (do
    match ← ((do
      let i884 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
      let i885 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i886 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i887 ← Zig.callR (math_rotr__anon_40479be1b309 i886 (6 : BitVec 32))
      let i888 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i889 ← Zig.callR (math_rotr__anon_40479be1b309 i888 (11 : BitVec 32))
      let i890 ← pure (i887 ^^^ i889)
      let i891 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i892 ← Zig.callR (math_rotr__anon_40479be1b309 i891 (25 : BitVec 32))
      let i893 ← pure (i890 ^^^ i892)
      let i894 ← pure (Zig.addWrap i885 i893)
      let i895 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i896 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i897 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i898 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i899 ← pure (i897 ^^^ i898)
      let i900 ← pure (i896 &&& i899)
      let i901 ← pure (i895 ^^^ i900)
      let i902 ← pure (Zig.addWrap i894 i901)
      let i903 ← pure (Zig.addWrap i902 (2614888103 : BitVec 32))
      let i904 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (14 : BitVec 64)))
      let i905 ← Zig.load (BitVec 32) 8 i904
      let i906 ← pure (Zig.addWrap i903 i905)
      let _i907 ← Zig.store (α := BitVec 32) 4 i884 i906
      let i908 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
      let i909 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i910 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i911 ← pure (Zig.addWrap i909 i910)
      let _i912 ← Zig.store (α := BitVec 32) 4 i908 i911
      let i913 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
      let i914 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i915 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i916 ← Zig.callR (math_rotr__anon_40479be1b309 i915 (2 : BitVec 32))
      let i917 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i918 ← Zig.callR (math_rotr__anon_40479be1b309 i917 (13 : BitVec 32))
      let i919 ← pure (i916 ^^^ i918)
      let i920 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i921 ← Zig.callR (math_rotr__anon_40479be1b309 i920 (22 : BitVec 32))
      let i922 ← pure (i919 ^^^ i921)
      let i923 ← pure (Zig.addWrap i914 i922)
      let i924 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i925 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i926 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i927 ← pure (i925 ||| i926)
      let i928 ← pure (i924 &&& i927)
      let i929 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i930 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i931 ← pure (i929 &&& i930)
      let i932 ← pure (i928 ||| i931)
      let i933 ← pure (Zig.addWrap i923 i932)
      let _i934 ← Zig.store (α := BitVec 32) 4 i913 i933
      pure .br883) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br883 => (do
      match ← ((do
        let i937 ← pure i144
        let i938 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i939 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i940 ← Zig.callR (math_rotr__anon_40479be1b309 i939 (6 : BitVec 32))
        let i941 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i942 ← Zig.callR (math_rotr__anon_40479be1b309 i941 (11 : BitVec 32))
        let i943 ← pure (i940 ^^^ i942)
        let i944 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i945 ← Zig.callR (math_rotr__anon_40479be1b309 i944 (25 : BitVec 32))
        let i946 ← pure (i943 ^^^ i945)
        let i947 ← pure (Zig.addWrap i938 i946)
        let i948 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i949 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i950 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i951 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i952 ← pure (i950 ^^^ i951)
        let i953 ← pure (i949 &&& i952)
        let i954 ← pure (i948 ^^^ i953)
        let i955 ← pure (Zig.addWrap i947 i954)
        let i956 ← pure (Zig.addWrap i955 (3248222580 : BitVec 32))
        let i957 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (15 : BitVec 64)))
        let i958 ← pure (Zig.addWrap i956 i957)
        let _i959 ← Zig.store (α := BitVec 32) 4 i937 i958
        let i960 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
        let i961 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i962 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i963 ← pure (Zig.addWrap i961 i962)
        let _i964 ← Zig.store (α := BitVec 32) 4 i960 i963
        let i965 ← pure i144
        let i966 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i967 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i968 ← Zig.callR (math_rotr__anon_40479be1b309 i967 (2 : BitVec 32))
        let i969 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i970 ← Zig.callR (math_rotr__anon_40479be1b309 i969 (13 : BitVec 32))
        let i971 ← pure (i968 ^^^ i970)
        let i972 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i973 ← Zig.callR (math_rotr__anon_40479be1b309 i972 (22 : BitVec 32))
        let i974 ← pure (i971 ^^^ i973)
        let i975 ← pure (Zig.addWrap i966 i974)
        let i976 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i977 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i978 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i979 ← pure (i977 ||| i978)
        let i980 ← pure (i976 &&& i979)
        let i981 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i982 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i983 ← pure (i981 &&& i982)
        let i984 ← pure (i980 ||| i983)
        let i985 ← pure (Zig.addWrap i975 i984)
        let _i986 ← Zig.store (α := BitVec 32) 4 i965 i985
        pure .br936) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br936 => (do
        match ← ((do
          let i989 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
          let i990 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i991 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i992 ← Zig.callR (math_rotr__anon_40479be1b309 i991 (6 : BitVec 32))
          let i993 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i994 ← Zig.callR (math_rotr__anon_40479be1b309 i993 (11 : BitVec 32))
          let i995 ← pure (i992 ^^^ i994)
          let i996 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i997 ← Zig.callR (math_rotr__anon_40479be1b309 i996 (25 : BitVec 32))
          let i998 ← pure (i995 ^^^ i997)
          let i999 ← pure (Zig.addWrap i990 i998)
          let i1000 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1001 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i1002 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i1003 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i1004 ← pure (i1002 ^^^ i1003)
          let i1005 ← pure (i1001 &&& i1004)
          let i1006 ← pure (i1000 ^^^ i1005)
          let i1007 ← pure (Zig.addWrap i999 i1006)
          let i1008 ← pure (Zig.addWrap i1007 (3835390401 : BitVec 32))
          let i1009 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (16 : BitVec 64)))
          let i1010 ← Zig.load (BitVec 32) 16 i1009
          let i1011 ← pure (Zig.addWrap i1008 i1010)
          let _i1012 ← Zig.store (α := BitVec 32) 4 i989 i1011
          let i1013 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
          let i1014 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i1015 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1016 ← pure (Zig.addWrap i1014 i1015)
          let _i1017 ← Zig.store (α := BitVec 32) 4 i1013 i1016
          let i1018 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
          let i1019 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i1020 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1021 ← Zig.callR (math_rotr__anon_40479be1b309 i1020 (2 : BitVec 32))
          let i1022 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1023 ← Zig.callR (math_rotr__anon_40479be1b309 i1022 (13 : BitVec 32))
          let i1024 ← pure (i1021 ^^^ i1023)
          let i1025 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1026 ← Zig.callR (math_rotr__anon_40479be1b309 i1025 (22 : BitVec 32))
          let i1027 ← pure (i1024 ^^^ i1026)
          let i1028 ← pure (Zig.addWrap i1019 i1027)
          let i1029 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i1030 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1031 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1032 ← pure (i1030 ||| i1031)
          let i1033 ← pure (i1029 &&& i1032)
          let i1034 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i1035 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i1036 ← pure (i1034 &&& i1035)
          let i1037 ← pure (i1033 ||| i1036)
          let i1038 ← pure (Zig.addWrap i1028 i1037)
          let _i1039 ← Zig.store (α := BitVec 32) 4 i1018 i1038
          pure .br988) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br988 => (do
          match ← ((do
            let i1042 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
            let i1043 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1044 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1045 ← Zig.callR (math_rotr__anon_40479be1b309 i1044 (6 : BitVec 32))
            let i1046 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1047 ← Zig.callR (math_rotr__anon_40479be1b309 i1046 (11 : BitVec 32))
            let i1048 ← pure (i1045 ^^^ i1047)
            let i1049 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1050 ← Zig.callR (math_rotr__anon_40479be1b309 i1049 (25 : BitVec 32))
            let i1051 ← pure (i1048 ^^^ i1050)
            let i1052 ← pure (Zig.addWrap i1043 i1051)
            let i1053 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1054 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i1055 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i1056 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i1057 ← pure (i1055 ^^^ i1056)
            let i1058 ← pure (i1054 &&& i1057)
            let i1059 ← pure (i1053 ^^^ i1058)
            let i1060 ← pure (Zig.addWrap i1052 i1059)
            let i1061 ← pure (Zig.addWrap i1060 (4022224774 : BitVec 32))
            let i1062 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (17 : BitVec 64)))
            let i1063 ← pure (Zig.addWrap i1061 i1062)
            let _i1064 ← Zig.store (α := BitVec 32) 4 i1042 i1063
            let i1065 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
            let i1066 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i1067 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1068 ← pure (Zig.addWrap i1066 i1067)
            let _i1069 ← Zig.store (α := BitVec 32) 4 i1065 i1068
            let i1070 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
            let i1071 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i1072 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1073 ← Zig.callR (math_rotr__anon_40479be1b309 i1072 (2 : BitVec 32))
            let i1074 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1075 ← Zig.callR (math_rotr__anon_40479be1b309 i1074 (13 : BitVec 32))
            let i1076 ← pure (i1073 ^^^ i1075)
            let i1077 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1078 ← Zig.callR (math_rotr__anon_40479be1b309 i1077 (22 : BitVec 32))
            let i1079 ← pure (i1076 ^^^ i1078)
            let i1080 ← pure (Zig.addWrap i1071 i1079)
            let i1081 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i1082 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1083 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1084 ← pure (i1082 ||| i1083)
            let i1085 ← pure (i1081 &&& i1084)
            let i1086 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i1087 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i1088 ← pure (i1086 &&& i1087)
            let i1089 ← pure (i1085 ||| i1088)
            let i1090 ← pure (Zig.addWrap i1080 i1089)
            let _i1091 ← Zig.store (α := BitVec 32) 4 i1070 i1090
            pure .br1041) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br1041 => (do
            match ← ((do
              let i1094 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
              let i1095 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i1096 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i1097 ← Zig.callR (math_rotr__anon_40479be1b309 i1096 (6 : BitVec 32))
              let i1098 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i1099 ← Zig.callR (math_rotr__anon_40479be1b309 i1098 (11 : BitVec 32))
              let i1100 ← pure (i1097 ^^^ i1099)
              let i1101 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i1102 ← Zig.callR (math_rotr__anon_40479be1b309 i1101 (25 : BitVec 32))
              let i1103 ← pure (i1100 ^^^ i1102)
              let i1104 ← pure (Zig.addWrap i1095 i1103)
              let i1105 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i1106 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i1107 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i1108 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i1109 ← pure (i1107 ^^^ i1108)
              let i1110 ← pure (i1106 &&& i1109)
              let i1111 ← pure (i1105 ^^^ i1110)
              let i1112 ← pure (Zig.addWrap i1104 i1111)
              let i1113 ← pure (Zig.addWrap i1112 (264347078 : BitVec 32))
              let i1114 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (18 : BitVec 64)))
              let i1115 ← Zig.load (BitVec 32) 8 i1114
              let i1116 ← pure (Zig.addWrap i1113 i1115)
              let _i1117 ← Zig.store (α := BitVec 32) 4 i1094 i1116
              let i1118 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
              let i1119 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i1120 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i1121 ← pure (Zig.addWrap i1119 i1120)
              let _i1122 ← Zig.store (α := BitVec 32) 4 i1118 i1121
              let i1123 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
              let i1124 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i1125 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i1126 ← Zig.callR (math_rotr__anon_40479be1b309 i1125 (2 : BitVec 32))
              let i1127 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i1128 ← Zig.callR (math_rotr__anon_40479be1b309 i1127 (13 : BitVec 32))
              let i1129 ← pure (i1126 ^^^ i1128)
              let i1130 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i1131 ← Zig.callR (math_rotr__anon_40479be1b309 i1130 (22 : BitVec 32))
              let i1132 ← pure (i1129 ^^^ i1131)
              let i1133 ← pure (Zig.addWrap i1124 i1132)
              let i1134 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i1135 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i1136 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i1137 ← pure (i1135 ||| i1136)
              let i1138 ← pure (i1134 &&& i1137)
              let i1139 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i1140 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i1141 ← pure (i1139 &&& i1140)
              let i1142 ← pure (i1138 ||| i1141)
              let i1143 ← pure (Zig.addWrap i1133 i1142)
              let _i1144 ← Zig.store (α := BitVec 32) 4 i1123 i1143
              pure .br1093) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br1093 => (do
              crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1146 p0 i2 i144)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part516 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i517 ← pure i144
    let i518 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i519 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i520 ← Zig.callR (math_rotr__anon_40479be1b309 i519 (6 : BitVec 32))
    let i521 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i522 ← Zig.callR (math_rotr__anon_40479be1b309 i521 (11 : BitVec 32))
    let i523 ← pure (i520 ^^^ i522)
    let i524 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i525 ← Zig.callR (math_rotr__anon_40479be1b309 i524 (25 : BitVec 32))
    let i526 ← pure (i523 ^^^ i525)
    let i527 ← pure (Zig.addWrap i518 i526)
    let i528 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i529 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i530 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i531 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i532 ← pure (i530 ^^^ i531)
    let i533 ← pure (i529 &&& i532)
    let i534 ← pure (i528 ^^^ i533)
    let i535 ← pure (Zig.addWrap i527 i534)
    let i536 ← pure (Zig.addWrap i535 (2870763221 : BitVec 32))
    let i537 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (7 : BitVec 64)))
    let i538 ← pure (Zig.addWrap i536 i537)
    let _i539 ← Zig.store (α := BitVec 32) 4 i517 i538
    let i540 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
    let i541 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i542 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i543 ← pure (Zig.addWrap i541 i542)
    let _i544 ← Zig.store (α := BitVec 32) 4 i540 i543
    let i545 ← pure i144
    let i546 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i547 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i548 ← Zig.callR (math_rotr__anon_40479be1b309 i547 (2 : BitVec 32))
    let i549 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i550 ← Zig.callR (math_rotr__anon_40479be1b309 i549 (13 : BitVec 32))
    let i551 ← pure (i548 ^^^ i550)
    let i552 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i553 ← Zig.callR (math_rotr__anon_40479be1b309 i552 (22 : BitVec 32))
    let i554 ← pure (i551 ^^^ i553)
    let i555 ← pure (Zig.addWrap i546 i554)
    let i556 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i557 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i558 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i559 ← pure (i557 ||| i558)
    let i560 ← pure (i556 &&& i559)
    let i561 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i562 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i563 ← pure (i561 &&& i562)
    let i564 ← pure (i560 ||| i563)
    let i565 ← pure (Zig.addWrap i555 i564)
    let _i566 ← Zig.store (α := BitVec 32) 4 i545 i565
    pure .br516) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br516 => (do
    match ← ((do
      let i569 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
      let i570 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i571 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i572 ← Zig.callR (math_rotr__anon_40479be1b309 i571 (6 : BitVec 32))
      let i573 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i574 ← Zig.callR (math_rotr__anon_40479be1b309 i573 (11 : BitVec 32))
      let i575 ← pure (i572 ^^^ i574)
      let i576 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i577 ← Zig.callR (math_rotr__anon_40479be1b309 i576 (25 : BitVec 32))
      let i578 ← pure (i575 ^^^ i577)
      let i579 ← pure (Zig.addWrap i570 i578)
      let i580 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i581 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i582 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i583 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i584 ← pure (i582 ^^^ i583)
      let i585 ← pure (i581 &&& i584)
      let i586 ← pure (i580 ^^^ i585)
      let i587 ← pure (Zig.addWrap i579 i586)
      let i588 ← pure (Zig.addWrap i587 (3624381080 : BitVec 32))
      let i589 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (8 : BitVec 64)))
      let i590 ← Zig.load (BitVec 32) 16 i589
      let i591 ← pure (Zig.addWrap i588 i590)
      let _i592 ← Zig.store (α := BitVec 32) 4 i569 i591
      let i593 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
      let i594 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i595 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i596 ← pure (Zig.addWrap i594 i595)
      let _i597 ← Zig.store (α := BitVec 32) 4 i593 i596
      let i598 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
      let i599 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i600 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i601 ← Zig.callR (math_rotr__anon_40479be1b309 i600 (2 : BitVec 32))
      let i602 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i603 ← Zig.callR (math_rotr__anon_40479be1b309 i602 (13 : BitVec 32))
      let i604 ← pure (i601 ^^^ i603)
      let i605 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i606 ← Zig.callR (math_rotr__anon_40479be1b309 i605 (22 : BitVec 32))
      let i607 ← pure (i604 ^^^ i606)
      let i608 ← pure (Zig.addWrap i599 i607)
      let i609 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i610 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i611 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i612 ← pure (i610 ||| i611)
      let i613 ← pure (i609 &&& i612)
      let i614 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i615 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i616 ← pure (i614 &&& i615)
      let i617 ← pure (i613 ||| i616)
      let i618 ← pure (Zig.addWrap i608 i617)
      let _i619 ← Zig.store (α := BitVec 32) 4 i598 i618
      pure .br568) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br568 => (do
      match ← ((do
        let i622 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
        let i623 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i624 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i625 ← Zig.callR (math_rotr__anon_40479be1b309 i624 (6 : BitVec 32))
        let i626 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i627 ← Zig.callR (math_rotr__anon_40479be1b309 i626 (11 : BitVec 32))
        let i628 ← pure (i625 ^^^ i627)
        let i629 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i630 ← Zig.callR (math_rotr__anon_40479be1b309 i629 (25 : BitVec 32))
        let i631 ← pure (i628 ^^^ i630)
        let i632 ← pure (Zig.addWrap i623 i631)
        let i633 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i634 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i635 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i636 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i637 ← pure (i635 ^^^ i636)
        let i638 ← pure (i634 &&& i637)
        let i639 ← pure (i633 ^^^ i638)
        let i640 ← pure (Zig.addWrap i632 i639)
        let i641 ← pure (Zig.addWrap i640 (310598401 : BitVec 32))
        let i642 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (9 : BitVec 64)))
        let i643 ← pure (Zig.addWrap i641 i642)
        let _i644 ← Zig.store (α := BitVec 32) 4 i622 i643
        let i645 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
        let i646 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i647 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i648 ← pure (Zig.addWrap i646 i647)
        let _i649 ← Zig.store (α := BitVec 32) 4 i645 i648
        let i650 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
        let i651 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i652 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i653 ← Zig.callR (math_rotr__anon_40479be1b309 i652 (2 : BitVec 32))
        let i654 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i655 ← Zig.callR (math_rotr__anon_40479be1b309 i654 (13 : BitVec 32))
        let i656 ← pure (i653 ^^^ i655)
        let i657 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i658 ← Zig.callR (math_rotr__anon_40479be1b309 i657 (22 : BitVec 32))
        let i659 ← pure (i656 ^^^ i658)
        let i660 ← pure (Zig.addWrap i651 i659)
        let i661 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i662 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i663 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i664 ← pure (i662 ||| i663)
        let i665 ← pure (i661 &&& i664)
        let i666 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i667 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i668 ← pure (i666 &&& i667)
        let i669 ← pure (i665 ||| i668)
        let i670 ← pure (Zig.addWrap i660 i669)
        let _i671 ← Zig.store (α := BitVec 32) 4 i650 i670
        pure .br621) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br621 => (do
        match ← ((do
          let i674 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
          let i675 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i676 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i677 ← Zig.callR (math_rotr__anon_40479be1b309 i676 (6 : BitVec 32))
          let i678 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i679 ← Zig.callR (math_rotr__anon_40479be1b309 i678 (11 : BitVec 32))
          let i680 ← pure (i677 ^^^ i679)
          let i681 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i682 ← Zig.callR (math_rotr__anon_40479be1b309 i681 (25 : BitVec 32))
          let i683 ← pure (i680 ^^^ i682)
          let i684 ← pure (Zig.addWrap i675 i683)
          let i685 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i686 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i687 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i688 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i689 ← pure (i687 ^^^ i688)
          let i690 ← pure (i686 &&& i689)
          let i691 ← pure (i685 ^^^ i690)
          let i692 ← pure (Zig.addWrap i684 i691)
          let i693 ← pure (Zig.addWrap i692 (607225278 : BitVec 32))
          let i694 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (10 : BitVec 64)))
          let i695 ← Zig.load (BitVec 32) 8 i694
          let i696 ← pure (Zig.addWrap i693 i695)
          let _i697 ← Zig.store (α := BitVec 32) 4 i674 i696
          let i698 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
          let i699 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i700 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i701 ← pure (Zig.addWrap i699 i700)
          let _i702 ← Zig.store (α := BitVec 32) 4 i698 i701
          let i703 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
          let i704 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i705 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i706 ← Zig.callR (math_rotr__anon_40479be1b309 i705 (2 : BitVec 32))
          let i707 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i708 ← Zig.callR (math_rotr__anon_40479be1b309 i707 (13 : BitVec 32))
          let i709 ← pure (i706 ^^^ i708)
          let i710 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i711 ← Zig.callR (math_rotr__anon_40479be1b309 i710 (22 : BitVec 32))
          let i712 ← pure (i709 ^^^ i711)
          let i713 ← pure (Zig.addWrap i704 i712)
          let i714 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i715 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i716 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i717 ← pure (i715 ||| i716)
          let i718 ← pure (i714 &&& i717)
          let i719 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i720 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i721 ← pure (i719 &&& i720)
          let i722 ← pure (i718 ||| i721)
          let i723 ← pure (Zig.addWrap i713 i722)
          let _i724 ← Zig.store (α := BitVec 32) 4 i703 i723
          pure .br673) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br673 => (do
          match ← ((do
            let i727 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
            let i728 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i729 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i730 ← Zig.callR (math_rotr__anon_40479be1b309 i729 (6 : BitVec 32))
            let i731 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i732 ← Zig.callR (math_rotr__anon_40479be1b309 i731 (11 : BitVec 32))
            let i733 ← pure (i730 ^^^ i732)
            let i734 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i735 ← Zig.callR (math_rotr__anon_40479be1b309 i734 (25 : BitVec 32))
            let i736 ← pure (i733 ^^^ i735)
            let i737 ← pure (Zig.addWrap i728 i736)
            let i738 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i739 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i740 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i741 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i742 ← pure (i740 ^^^ i741)
            let i743 ← pure (i739 &&& i742)
            let i744 ← pure (i738 ^^^ i743)
            let i745 ← pure (Zig.addWrap i737 i744)
            let i746 ← pure (Zig.addWrap i745 (1426881987 : BitVec 32))
            let i747 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (11 : BitVec 64)))
            let i748 ← pure (Zig.addWrap i746 i747)
            let _i749 ← Zig.store (α := BitVec 32) 4 i727 i748
            let i750 ← pure i144
            let i751 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i752 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i753 ← pure (Zig.addWrap i751 i752)
            let _i754 ← Zig.store (α := BitVec 32) 4 i750 i753
            let i755 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
            let i756 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i757 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i758 ← Zig.callR (math_rotr__anon_40479be1b309 i757 (2 : BitVec 32))
            let i759 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i760 ← Zig.callR (math_rotr__anon_40479be1b309 i759 (13 : BitVec 32))
            let i761 ← pure (i758 ^^^ i760)
            let i762 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i763 ← Zig.callR (math_rotr__anon_40479be1b309 i762 (22 : BitVec 32))
            let i764 ← pure (i761 ^^^ i763)
            let i765 ← pure (Zig.addWrap i756 i764)
            let i766 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i767 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i768 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i769 ← pure (i767 ||| i768)
            let i770 ← pure (i766 &&& i769)
            let i771 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i772 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i773 ← pure (i771 &&& i772)
            let i774 ← pure (i770 ||| i773)
            let i775 ← pure (Zig.addWrap i765 i774)
            let _i776 ← Zig.store (α := BitVec 32) 4 i755 i775
            pure .br726) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br726 => (do
            match ← ((do
              let i779 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
              let i780 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i781 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i782 ← Zig.callR (math_rotr__anon_40479be1b309 i781 (6 : BitVec 32))
              let i783 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i784 ← Zig.callR (math_rotr__anon_40479be1b309 i783 (11 : BitVec 32))
              let i785 ← pure (i782 ^^^ i784)
              let i786 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i787 ← Zig.callR (math_rotr__anon_40479be1b309 i786 (25 : BitVec 32))
              let i788 ← pure (i785 ^^^ i787)
              let i789 ← pure (Zig.addWrap i780 i788)
              let i790 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i791 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
              let i792 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
              let i793 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
              let i794 ← pure (i792 ^^^ i793)
              let i795 ← pure (i791 &&& i794)
              let i796 ← pure (i790 ^^^ i795)
              let i797 ← pure (Zig.addWrap i789 i796)
              let i798 ← pure (Zig.addWrap i797 (1925078388 : BitVec 32))
              let i799 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (12 : BitVec 64)))
              let i800 ← Zig.load (BitVec 32) 16 i799
              let i801 ← pure (Zig.addWrap i798 i800)
              let _i802 ← Zig.store (α := BitVec 32) 4 i779 i801
              let i803 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
              let i804 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
              let i805 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i806 ← pure (Zig.addWrap i804 i805)
              let _i807 ← Zig.store (α := BitVec 32) 4 i803 i806
              let i808 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
              let i809 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
              let i810 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i811 ← Zig.callR (math_rotr__anon_40479be1b309 i810 (2 : BitVec 32))
              let i812 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i813 ← Zig.callR (math_rotr__anon_40479be1b309 i812 (13 : BitVec 32))
              let i814 ← pure (i811 ^^^ i813)
              let i815 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i816 ← Zig.callR (math_rotr__anon_40479be1b309 i815 (22 : BitVec 32))
              let i817 ← pure (i814 ^^^ i816)
              let i818 ← pure (Zig.addWrap i809 i817)
              let i819 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
              let i820 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i821 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i822 ← pure (i820 ||| i821)
              let i823 ← pure (i819 &&& i822)
              let i824 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
              let i825 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
              let i826 ← pure (i824 &&& i825)
              let i827 ← pure (i823 ||| i826)
              let i828 ← pure (Zig.addWrap i818 i827)
              let _i829 ← Zig.store (α := BitVec 32) 4 i808 i828
              pure .br778) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
            | .br778 => (do
              crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part831 p0 i2 i144)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part253 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i144 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit := do
  match ← ((do
    let i254 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
    let i255 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i256 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i257 ← Zig.callR (math_rotr__anon_40479be1b309 i256 (6 : BitVec 32))
    let i258 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i259 ← Zig.callR (math_rotr__anon_40479be1b309 i258 (11 : BitVec 32))
    let i260 ← pure (i257 ^^^ i259)
    let i261 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i262 ← Zig.callR (math_rotr__anon_40479be1b309 i261 (25 : BitVec 32))
    let i263 ← pure (i260 ^^^ i262)
    let i264 ← pure (Zig.addWrap i255 i263)
    let i265 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i266 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
    let i267 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
    let i268 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
    let i269 ← pure (i267 ^^^ i268)
    let i270 ← pure (i266 &&& i269)
    let i271 ← pure (i265 ^^^ i270)
    let i272 ← pure (Zig.addWrap i264 i271)
    let i273 ← pure (Zig.addWrap i272 (3049323471 : BitVec 32))
    let i274 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (2 : BitVec 64)))
    let i275 ← Zig.load (BitVec 32) 8 i274
    let i276 ← pure (Zig.addWrap i273 i275)
    let _i277 ← Zig.store (α := BitVec 32) 4 i254 i276
    let i278 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
    let i279 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
    let i280 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i281 ← pure (Zig.addWrap i279 i280)
    let _i282 ← Zig.store (α := BitVec 32) 4 i278 i281
    let i283 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
    let i284 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
    let i285 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i286 ← Zig.callR (math_rotr__anon_40479be1b309 i285 (2 : BitVec 32))
    let i287 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i288 ← Zig.callR (math_rotr__anon_40479be1b309 i287 (13 : BitVec 32))
    let i289 ← pure (i286 ^^^ i288)
    let i290 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i291 ← Zig.callR (math_rotr__anon_40479be1b309 i290 (22 : BitVec 32))
    let i292 ← pure (i289 ^^^ i291)
    let i293 ← pure (Zig.addWrap i284 i292)
    let i294 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
    let i295 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i296 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i297 ← pure (i295 ||| i296)
    let i298 ← pure (i294 &&& i297)
    let i299 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
    let i300 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
    let i301 ← pure (i299 &&& i300)
    let i302 ← pure (i298 ||| i301)
    let i303 ← pure (Zig.addWrap i293 i302)
    let _i304 ← Zig.store (α := BitVec 32) 4 i283 i303
    pure .br253) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
  | .br253 => (do
    match ← ((do
      let i307 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
      let i308 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i309 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i310 ← Zig.callR (math_rotr__anon_40479be1b309 i309 (6 : BitVec 32))
      let i311 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i312 ← Zig.callR (math_rotr__anon_40479be1b309 i311 (11 : BitVec 32))
      let i313 ← pure (i310 ^^^ i312)
      let i314 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i315 ← Zig.callR (math_rotr__anon_40479be1b309 i314 (25 : BitVec 32))
      let i316 ← pure (i313 ^^^ i315)
      let i317 ← pure (Zig.addWrap i308 i316)
      let i318 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i319 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
      let i320 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
      let i321 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
      let i322 ← pure (i320 ^^^ i321)
      let i323 ← pure (i319 &&& i322)
      let i324 ← pure (i318 ^^^ i323)
      let i325 ← pure (Zig.addWrap i317 i324)
      let i326 ← pure (Zig.addWrap i325 (3921009573 : BitVec 32))
      let i327 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (3 : BitVec 64)))
      let i328 ← pure (Zig.addWrap i326 i327)
      let _i329 ← Zig.store (α := BitVec 32) 4 i307 i328
      let i330 ← pure i144
      let i331 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
      let i332 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i333 ← pure (Zig.addWrap i331 i332)
      let _i334 ← Zig.store (α := BitVec 32) 4 i330 i333
      let i335 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (4 : BitVec 64)))
      let i336 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
      let i337 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i338 ← Zig.callR (math_rotr__anon_40479be1b309 i337 (2 : BitVec 32))
      let i339 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i340 ← Zig.callR (math_rotr__anon_40479be1b309 i339 (13 : BitVec 32))
      let i341 ← pure (i338 ^^^ i340)
      let i342 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i343 ← Zig.callR (math_rotr__anon_40479be1b309 i342 (22 : BitVec 32))
      let i344 ← pure (i341 ^^^ i343)
      let i345 ← pure (Zig.addWrap i336 i344)
      let i346 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
      let i347 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i348 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i349 ← pure (i347 ||| i348)
      let i350 ← pure (i346 &&& i349)
      let i351 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
      let i352 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
      let i353 ← pure (i351 &&& i352)
      let i354 ← pure (i350 ||| i353)
      let i355 ← pure (Zig.addWrap i345 i354)
      let _i356 ← Zig.store (α := BitVec 32) 4 i335 i355
      pure .br306) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br306 => (do
      match ← ((do
        let i359 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
        let i360 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i361 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i362 ← Zig.callR (math_rotr__anon_40479be1b309 i361 (6 : BitVec 32))
        let i363 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i364 ← Zig.callR (math_rotr__anon_40479be1b309 i363 (11 : BitVec 32))
        let i365 ← pure (i362 ^^^ i364)
        let i366 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i367 ← Zig.callR (math_rotr__anon_40479be1b309 i366 (25 : BitVec 32))
        let i368 ← pure (i365 ^^^ i367)
        let i369 ← pure (Zig.addWrap i360 i368)
        let i370 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i371 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
        let i372 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
        let i373 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
        let i374 ← pure (i372 ^^^ i373)
        let i375 ← pure (i371 &&& i374)
        let i376 ← pure (i370 ^^^ i375)
        let i377 ← pure (Zig.addWrap i369 i376)
        let i378 ← pure (Zig.addWrap i377 (961987163 : BitVec 32))
        let i379 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (4 : BitVec 64)))
        let i380 ← Zig.load (BitVec 32) 16 i379
        let i381 ← pure (Zig.addWrap i378 i380)
        let _i382 ← Zig.store (α := BitVec 32) 4 i359 i381
        let i383 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
        let i384 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
        let i385 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i386 ← pure (Zig.addWrap i384 i385)
        let _i387 ← Zig.store (α := BitVec 32) 4 i383 i386
        let i388 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
        let i389 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
        let i390 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i391 ← Zig.callR (math_rotr__anon_40479be1b309 i390 (2 : BitVec 32))
        let i392 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i393 ← Zig.callR (math_rotr__anon_40479be1b309 i392 (13 : BitVec 32))
        let i394 ← pure (i391 ^^^ i393)
        let i395 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i396 ← Zig.callR (math_rotr__anon_40479be1b309 i395 (22 : BitVec 32))
        let i397 ← pure (i394 ^^^ i396)
        let i398 ← pure (Zig.addWrap i389 i397)
        let i399 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
        let i400 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i401 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i402 ← pure (i400 ||| i401)
        let i403 ← pure (i399 &&& i402)
        let i404 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
        let i405 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
        let i406 ← pure (i404 &&& i405)
        let i407 ← pure (i403 ||| i406)
        let i408 ← pure (Zig.addWrap i398 i407)
        let _i409 ← Zig.store (α := BitVec 32) 4 i388 i408
        pure .br358) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br358 => (do
        match ← ((do
          let i412 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
          let i413 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i414 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i415 ← Zig.callR (math_rotr__anon_40479be1b309 i414 (6 : BitVec 32))
          let i416 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i417 ← Zig.callR (math_rotr__anon_40479be1b309 i416 (11 : BitVec 32))
          let i418 ← pure (i415 ^^^ i417)
          let i419 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i420 ← Zig.callR (math_rotr__anon_40479be1b309 i419 (25 : BitVec 32))
          let i421 ← pure (i418 ^^^ i420)
          let i422 ← pure (Zig.addWrap i413 i421)
          let i423 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i424 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i425 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i426 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i427 ← pure (i425 ^^^ i426)
          let i428 ← pure (i424 &&& i427)
          let i429 ← pure (i423 ^^^ i428)
          let i430 ← pure (Zig.addWrap i422 i429)
          let i431 ← pure (Zig.addWrap i430 (1508970993 : BitVec 32))
          let i432 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (5 : BitVec 64)))
          let i433 ← pure (Zig.addWrap i431 i432)
          let _i434 ← Zig.store (α := BitVec 32) 4 i412 i433
          let i435 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
          let i436 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i437 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i438 ← pure (Zig.addWrap i436 i437)
          let _i439 ← Zig.store (α := BitVec 32) 4 i435 i438
          let i440 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
          let i441 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i442 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i443 ← Zig.callR (math_rotr__anon_40479be1b309 i442 (2 : BitVec 32))
          let i444 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i445 ← Zig.callR (math_rotr__anon_40479be1b309 i444 (13 : BitVec 32))
          let i446 ← pure (i443 ^^^ i445)
          let i447 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i448 ← Zig.callR (math_rotr__anon_40479be1b309 i447 (22 : BitVec 32))
          let i449 ← pure (i446 ^^^ i448)
          let i450 ← pure (Zig.addWrap i441 i449)
          let i451 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i452 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i453 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i454 ← pure (i452 ||| i453)
          let i455 ← pure (i451 &&& i454)
          let i456 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i457 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i458 ← pure (i456 &&& i457)
          let i459 ← pure (i455 ||| i458)
          let i460 ← pure (Zig.addWrap i450 i459)
          let _i461 ← Zig.store (α := BitVec 32) 4 i440 i460
          pure .br411) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br411 => (do
          match ← ((do
            let i464 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
            let i465 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i466 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i467 ← Zig.callR (math_rotr__anon_40479be1b309 i466 (6 : BitVec 32))
            let i468 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i469 ← Zig.callR (math_rotr__anon_40479be1b309 i468 (11 : BitVec 32))
            let i470 ← pure (i467 ^^^ i469)
            let i471 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i472 ← Zig.callR (math_rotr__anon_40479be1b309 i471 (25 : BitVec 32))
            let i473 ← pure (i470 ^^^ i472)
            let i474 ← pure (Zig.addWrap i465 i473)
            let i475 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i476 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i477 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i478 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i479 ← pure (i477 ^^^ i478)
            let i480 ← pure (i476 &&& i479)
            let i481 ← pure (i475 ^^^ i480)
            let i482 ← pure (Zig.addWrap i474 i481)
            let i483 ← pure (Zig.addWrap i482 (2453635748 : BitVec 32))
            let i484 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (6 : BitVec 64)))
            let i485 ← Zig.load (BitVec 32) 8 i484
            let i486 ← pure (Zig.addWrap i483 i485)
            let _i487 ← Zig.store (α := BitVec 32) 4 i464 i486
            let i488 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (5 : BitVec 64)))
            let i489 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i490 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i491 ← pure (Zig.addWrap i489 i490)
            let _i492 ← Zig.store (α := BitVec 32) 4 i488 i491
            let i493 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (1 : BitVec 64)))
            let i494 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i495 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i496 ← Zig.callR (math_rotr__anon_40479be1b309 i495 (2 : BitVec 32))
            let i497 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i498 ← Zig.callR (math_rotr__anon_40479be1b309 i497 (13 : BitVec 32))
            let i499 ← pure (i496 ^^^ i498)
            let i500 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i501 ← Zig.callR (math_rotr__anon_40479be1b309 i500 (22 : BitVec 32))
            let i502 ← pure (i499 ^^^ i501)
            let i503 ← pure (Zig.addWrap i494 i502)
            let i504 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i505 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i506 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i507 ← pure (i505 ||| i506)
            let i508 ← pure (i504 &&& i507)
            let i509 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i510 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i511 ← pure (i509 &&& i510)
            let i512 ← pure (i508 ||| i511)
            let i513 ← pure (Zig.addWrap i503 i512)
            let _i514 ← Zig.store (α := BitVec 32) 4 i493 i513
            pure .br463) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br463 => (do
            crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part516 p0 i2 i144)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let s2 ← Zig.allocStack 256 16
  let s144 ← Zig.allocStack 32 4
  let e ← ((do
    let i2 ← pure (← get).s
    let _i3 ← Zig.storeUndef (Vector (BitVec 32) 64) 16 i2
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure (p1)
    match ← ((do
      Zig.loop (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8 i2 i6) crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.again8) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
    | .br7 => (do
      let _i36 ← modify (fun s => { s with i := (16 : BitVec 64) })
      match ← ((do
        Zig.loop (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38 i2) crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.again38) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
      | .br37 => (do
        let i144 ← pure (← get).v
        let i145 ← pure p0
        let i146 ← Zig.load (Vector (BitVec 32) 8) 16 i145
        let _i147 ← Zig.store (α := Vector (BitVec 32) 8) 4 i144 i146
        match ← ((do
          let i149 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
          let i150 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i151 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i152 ← Zig.callR (math_rotr__anon_40479be1b309 i151 (6 : BitVec 32))
          let i153 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i154 ← Zig.callR (math_rotr__anon_40479be1b309 i153 (11 : BitVec 32))
          let i155 ← pure (i152 ^^^ i154)
          let i156 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i157 ← Zig.callR (math_rotr__anon_40479be1b309 i156 (25 : BitVec 32))
          let i158 ← pure (i155 ^^^ i157)
          let i159 ← pure (Zig.addWrap i150 i158)
          let i160 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i161 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
          let i162 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
          let i163 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
          let i164 ← pure (i162 ^^^ i163)
          let i165 ← pure (i161 &&& i164)
          let i166 ← pure (i160 ^^^ i165)
          let i167 ← pure (Zig.addWrap i159 i166)
          let i168 ← pure (Zig.addWrap i167 (1116352408 : BitVec 32))
          let i169 ← pure i2
          let i170 ← Zig.load (BitVec 32) 16 i169
          let i171 ← pure (Zig.addWrap i168 i170)
          let _i172 ← Zig.store (α := BitVec 32) 4 i149 i171
          let i173 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (3 : BitVec 64)))
          let i174 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
          let i175 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i176 ← pure (Zig.addWrap i174 i175)
          let _i177 ← Zig.store (α := BitVec 32) 4 i173 i176
          let i178 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (7 : BitVec 64)))
          let i179 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
          let i180 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i181 ← Zig.callR (math_rotr__anon_40479be1b309 i180 (2 : BitVec 32))
          let i182 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i183 ← Zig.callR (math_rotr__anon_40479be1b309 i182 (13 : BitVec 32))
          let i184 ← pure (i181 ^^^ i183)
          let i185 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i186 ← Zig.callR (math_rotr__anon_40479be1b309 i185 (22 : BitVec 32))
          let i187 ← pure (i184 ^^^ i186)
          let i188 ← pure (Zig.addWrap i179 i187)
          let i189 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
          let i190 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i191 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i192 ← pure (i190 ||| i191)
          let i193 ← pure (i189 &&& i192)
          let i194 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
          let i195 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
          let i196 ← pure (i194 &&& i195)
          let i197 ← pure (i193 ||| i196)
          let i198 ← pure (Zig.addWrap i188 i197)
          let _i199 ← Zig.store (α := BitVec 32) 4 i178 i198
          pure .br148) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
        | .br148 => (do
          match ← ((do
            let i202 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
            let i203 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i204 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i205 ← Zig.callR (math_rotr__anon_40479be1b309 i204 (6 : BitVec 32))
            let i206 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i207 ← Zig.callR (math_rotr__anon_40479be1b309 i206 (11 : BitVec 32))
            let i208 ← pure (i205 ^^^ i207)
            let i209 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i210 ← Zig.callR (math_rotr__anon_40479be1b309 i209 (25 : BitVec 32))
            let i211 ← pure (i208 ^^^ i210)
            let i212 ← pure (Zig.addWrap i203 i211)
            let i213 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i214 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (3 : BitVec 64)))
            let i215 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (4 : BitVec 64)))
            let i216 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (5 : BitVec 64)))
            let i217 ← pure (i215 ^^^ i216)
            let i218 ← pure (i214 &&& i217)
            let i219 ← pure (i213 ^^^ i218)
            let i220 ← pure (Zig.addWrap i212 i219)
            let i221 ← pure (Zig.addWrap i220 (1899447441 : BitVec 32))
            let i222 ← Zig.callM (Zig.load (BitVec 32) 4 (i2.elem 4 (1 : BitVec 64)))
            let i223 ← pure (Zig.addWrap i221 i222)
            let _i224 ← Zig.store (α := BitVec 32) 4 i202 i223
            let i225 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (2 : BitVec 64)))
            let i226 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (2 : BitVec 64)))
            let i227 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i228 ← pure (Zig.addWrap i226 i227)
            let _i229 ← Zig.store (α := BitVec 32) 4 i225 i228
            let i230 ← Zig.callM (Zig.ptrProject i144 (·.elem 4 (6 : BitVec 64)))
            let i231 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (6 : BitVec 64)))
            let i232 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i233 ← Zig.callR (math_rotr__anon_40479be1b309 i232 (2 : BitVec 32))
            let i234 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i235 ← Zig.callR (math_rotr__anon_40479be1b309 i234 (13 : BitVec 32))
            let i236 ← pure (i233 ^^^ i235)
            let i237 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i238 ← Zig.callR (math_rotr__anon_40479be1b309 i237 (22 : BitVec 32))
            let i239 ← pure (i236 ^^^ i238)
            let i240 ← pure (Zig.addWrap i231 i239)
            let i241 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (7 : BitVec 64)))
            let i242 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i243 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i244 ← pure (i242 ||| i243)
            let i245 ← pure (i241 &&& i244)
            let i246 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (0 : BitVec 64)))
            let i247 ← Zig.callM (Zig.load (BitVec 32) 4 (i144.elem 4 (1 : BitVec 64)))
            let i248 ← pure (i246 &&& i247)
            let i249 ← pure (i245 ||| i248)
            let i250 ← pure (Zig.addWrap i240 i249)
            let _i251 ← Zig.store (α := BitVec 32) 4 i230 i250
            pure .br201) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit) with
          | .br201 => (do
            crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part253 p0 i2 i144)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundExit).run' { (default : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_roundLocals) with s := s2, v := s144 }
  Zig.free s144
  Zig.free s2
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop3513 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop38 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.loop8 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part3246 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2931 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2616 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2353 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part2038 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1723 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1461 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part1146 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part831 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part516 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round.part253 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round

structure crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals where
  i : BitVec 64
  len : BitVec 64
  local108 : BitVec 64
  deriving Inhabited

inductive crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit where
  | ret
  | br9
  | br16
  | br29
  | br40
  | br82
  | br73
  | br71
  | br124
  | br129
  | br113
  | br110
  | rep72
  | rep111

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.again111 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit → Bool
  | .rep111 => true
  | _ => false

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.again72 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit → Bool
  | .rep72 => true
  | _ => false

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop111 (p1 : Zig.Ptr) (i107 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit := do
  Zig.callM Zig.tick
  let i112 ← pure ((← get).local108)
  match ← ((do
    let i114 ← pure (i112)
    let i115 ← pure (Zig.lt false i114 (8 : BitVec 64))
    if i115 then (do
      let i117 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i112 >>= fun _ => Zig.load (BitVec 32) 4 (i107.elem 4 i112))
      let i118 ← Zig.mul false (4 : BitVec 64) i112
      let i119 ← pure (p1)
      let i120 ← Zig.callM (Zig.ptrProject i119 (·.elem 1 i118))
      let i121 ← Zig.add false i118 (4 : BitVec 64) (safe := false)
      let i122 ← pure (i120)
      let i123 ← pure (Zig.le false i121 (32 : BitVec 64))
      match ← ((do
        if i123 then (do
          pure .br124)
        else (do
          throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals 127 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
      | .br124 => (do
        match ← ((do
          let i130 ← pure (Zig.byteSwap i117)
          let i131 ← (pure (Zig.BitCast.toLanes (n := 4) (w := 8) (i130)) : Zig.Result (Vector (BitVec 8) 4))
          let _i132 ← Zig.store (α := Vector (BitVec 8) 4) 1 i122 i131
          pure .br129) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
        | .br129 => (do
          pure .br113)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br110)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
  | .br113 => (do
    let i136 ← Zig.add false i112 (1 : BitVec 64) (safe := false)
    let _i137 ← modify (fun s => { s with local108 := i136 })
    pure .rep111)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop72 (p0 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i74 ← pure ((← get).i)
    let i75 ← pure (i74)
    let i76 ← pure (Zig.lt false i75 (8 : BitVec 64))
    if i76 then (do
      let i78 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
      let i79 ← pure ((← get).i)
      let i80 ← Zig.sub false (63 : BitVec 64) i79
      let i81 ← pure (Zig.lt false i80 (64 : BitVec 64))
      match ← ((do
        if i81 then (do
          pure .br82)
        else (do
          throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals 85 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
      | .br82 => (do
        let i87 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i80) >>= fun _ => Zig.callM (Zig.ptrProject i78 (·.elem 1 i80))
        let i88 ← pure ((← get).len)
        let i89 ← pure (i88 &&& (255 : BitVec 64))
        let i90 ← Zig.intCast false false 8 i89
        let _i91 ← Zig.store (α := BitVec 8) 1 i87 i90
        let i92 ← pure ((← get).len)
        let i93 ← pure (Zig.shr false i92 (8 : BitVec 6))
        let _i94 ← modify (fun s => { s with len := i93 })
        let i95 ← pure ((← get).i)
        let i96 ← Zig.add false i95 (1 : BitVec 64)
        let _i97 ← modify (fun s => { s with i := i96 })
        pure .br73)
      | e => pure e)
    else (do
      pure .br71)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
  | .br73 => (do
    pure .rep72)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
    let i3 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
    let i4 ← Zig.load (BitVec 8) 1 i3
    let i5 ← pure (i2)
    let i6 ← Zig.intCast false false 64 i4 (safe := false)
    let i7 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 i6))
    let i8 ← pure (Zig.le false i6 (64 : BitVec 64))
    match ← ((do
      if i8 then (do
        pure .br9)
      else (do
        throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals 12 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
    | .br9 => (do
      let i14 ← Zig.sub false (64 : BitVec 64) i6 (safe := false)
      let i15 ← pure (Zig.le false (64 : BitVec 64) (64 : BitVec 64))
      match ← ((do
        if i15 then (do
          pure .br16)
        else (do
          throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals 19 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
      | .br16 => (do
        let i21 ← Zig.callM (Zig.checkSliceEnd (64 : BitVec 64) i6 i14 0 >>= fun _ => pure (⟨i7, i14⟩ : Zig.Slice))
        let _i22 ← pure i21.len
        let _i23 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i21.ptr i21.len (some (0 : BitVec 8)))
        let i24 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
        let i25 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
        let i26 ← Zig.load (BitVec 8) 1 i25
        let i27 ← Zig.intCast false false 64 i26 (safe := false)
        let i28 ← pure (Zig.lt false i27 (64 : BitVec 64))
        match ← ((do
          if i28 then (do
            pure .br29)
          else (do
            throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals 32 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
        | .br29 => (do
          let i34 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i27) >>= fun _ => Zig.callM (Zig.ptrProject i24 (·.elem 1 i27))
          let _i35 ← Zig.store (α := BitVec 8) 1 i34 (128 : BitVec 8)
          let i36 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
          let i37 ← Zig.load (BitVec 8) 1 i36
          let i38 ← Zig.add false i37 (1 : BitVec 8)
          let _i39 ← Zig.store (α := BitVec 8) 1 i36 i38
          match ← ((do
            let i41 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
            let i42 ← Zig.load (BitVec 8) 1 i41
            let i43 ← Zig.sub false (64 : BitVec 8) i42
            let i44 ← pure (Zig.lt false i43 (8 : BitVec 8))
            if i44 then (do
              let i46 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
              let i47 ← pure (i46)
              let _i48 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round p0 i47)
              let i49 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
              let i50 ← pure (i49)
              let i51 ← pure i50
              let i52 ← pure (i51)
              let _i53 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i52 (64 : BitVec 64) (some (0 : BitVec 8)))
              pure .br40)
            else (do
              pure .br40)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
          | .br40 => (do
            let _i57 ← modify (fun s => { s with i := (1 : BitVec 64) })
            let i59 ← Zig.callM (Zig.ptrProject p0 (·.add 32))
            let i60 ← Zig.load (BitVec 64) 8 i59
            let i61 ← pure (Zig.shr false i60 (5 : BitVec 6))
            let _i62 ← modify (fun s => { s with len := i61 })
            let i63 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
            let i64 ← Zig.callM (Zig.ptrProject i63 (·.elem 1 (63 : BitVec 64)))
            let i65 ← Zig.callM (Zig.ptrProject p0 (·.add 32))
            let i66 ← Zig.load (BitVec 64) 8 i65
            let i67 ← pure (i66 &&& (31 : BitVec 64))
            let i68 ← Zig.intCast false false 8 i67
            let i69 ← pure (Zig.shl i68 (3 : BitVec 3))
            let _i70 ← Zig.store (α := BitVec 8) 1 i64 i69
            match ← ((do
              Zig.loop (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop72 p0) crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.again72) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
            | .br71 => (do
              let i101 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
              let i102 ← pure (i101)
              let _i103 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round p0 i102)
              let i104 ← pure p0
              let i105 ← pure (i104)
              let i106 ← pure i105
              let i107 ← pure (i106)
              let _i109 ← modify (fun s => { s with local108 := (0 : BitVec 64) })
              match ← ((do
                Zig.loop (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop111 p1 i107) crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.again111) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit) with
              | .br110 => (do
                pure .ret)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalExit).run' (default : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_finalLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop111 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final.loop72 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final

structure crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_initLocals where
  deriving Inhabited

inductive crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_initExit where
  | ret (v : Zig.Bytes (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256))

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_init (p0 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_Options) : Zig.Result (Zig.Bytes (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256)) := do
  let e ← ((do
    pure (.ret (Zig.writeBytes ((Zig.Enc.encode (({ s := (#v[(1779033703 : BitVec 32), (3144134277 : BitVec 32), (1013904242 : BitVec 32), (2773480762 : BitVec 32), (1359893119 : BitVec 32), (2600822924 : BitVec 32), (528734635 : BitVec 32), (1541459225 : BitVec 32)] : Vector (BitVec 32) 8), buf := default, buf_len := (0 : BitVec 8), total_len := (0 : BitVec 64) } : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256) : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256))) 40 (Array.replicate 64 .undef)))) : Zig.M crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_initLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_initExit).run' (default : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_init

structure crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals where
  off : BitVec 64
  deriving Inhabited

inductive crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit where
  | ret
  | br8 (v : Bool)
  | br36
  | br48
  | br57
  | br69
  | br4
  | br99
  | br84
  | br82
  | br116
  | br124
  | br139
  | br148
  | br160
  | br173
  | br181
  | rep83

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.again83 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit → Bool
  | .rep83 => true
  | _ => false

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.loop83 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i85 ← pure ((← get).off)
    let i86 ← Zig.add false i85 (64 : BitVec 64)
    let i87 ← pure p1.len
    let i88 ← pure (i86)
    let i89 ← pure (i87)
    let i90 ← pure (Zig.le false i88 i89)
    if i90 then (do
      let i92 ← pure ((← get).off)
      let i93 ← pure p1.ptr
      let i94 ← Zig.callM (Zig.ptrProject i93 (·.elem 1 i92))
      let i95 ← Zig.add false i92 (64 : BitVec 64) (safe := false)
      let i96 ← pure (i94)
      let i97 ← pure p1.len
      let i98 ← pure (Zig.le false i95 i97)
      match ← ((do
        if i98 then (do
          pure .br99)
        else (do
          throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 102 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
      | .br99 => (do
        let _i104 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round p0 i96)
        let i105 ← pure ((← get).off)
        let i106 ← Zig.add false i105 (64 : BitVec 64)
        let _i107 ← modify (fun s => { s with off := i106 })
        pure .br84)
      | e => pure e)
    else (do
      pure .br82)) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
  | .br84 => (do
    pure .rep83)
  | e => pure e

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with off := (0 : BitVec 64) })
    match ← ((do
      let i5 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
      let i6 ← Zig.load (BitVec 8) 1 i5
      let i7 ← pure (i6 != (0 : BitVec 8))
      match ← ((do
        if i7 then (do
          let i10 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
          let i11 ← Zig.load (BitVec 8) 1 i10
          let i12 ← pure p1.len
          let i13 ← Zig.intCast false false 64 i11 (safe := false)
          let i14 ← Zig.add false i13 i12
          let i15 ← pure (i14)
          let i16 ← pure (Zig.ge false i15 (64 : BitVec 64))
          pure (.br8 i16))
        else (do
          pure (.br8 false))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
      | .br8 v8 => (do
        if v8 then (do
          let i20 ← pure ((← get).off)
          let i21 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
          let i22 ← Zig.load (BitVec 8) 1 i21
          let i23 ← Zig.sub false (64 : BitVec 8) i22
          let i24 ← Zig.intCast false false 64 i23 (safe := false)
          let i25 ← Zig.add false i20 i24
          let _i26 ← modify (fun s => { s with off := i25 })
          let i27 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
          let i28 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
          let i29 ← Zig.load (BitVec 8) 1 i28
          let i30 ← pure ((← get).off)
          let i31 ← pure (i27)
          let i32 ← Zig.intCast false false 64 i29 (safe := false)
          let i33 ← Zig.callM (Zig.ptrProject i31 (·.elem 1 i32))
          let i34 ← Zig.add false i32 i30 (safe := false)
          let i35 ← pure (Zig.le false i34 (64 : BitVec 64))
          match ← ((do
            if i35 then (do
              pure .br36)
            else (do
              throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 39 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
          | .br36 => (do
            let i41 ← Zig.callM (Zig.checkSliceEnd (64 : BitVec 64) i32 i30 0 >>= fun _ => pure (⟨i33, i30⟩ : Zig.Slice))
            let i42 ← pure ((← get).off)
            let i43 ← pure p1.ptr
            let i44 ← pure i43
            let i45 ← Zig.sub false i42 (0 : BitVec 64) (safe := false)
            let i46 ← pure p1.len
            let i47 ← pure (Zig.le false i42 i46)
            match ← ((do
              if i47 then (do
                pure .br48)
              else (do
                throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 51 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
            | .br48 => (do
              let i53 ← Zig.callM (Zig.checkSliceEnd p1.len (0 : BitVec 64) i45 0 >>= fun _ => pure (⟨i44, i45⟩ : Zig.Slice))
              let i54 ← pure i41.len
              let i55 ← pure i53.len
              let i56 ← pure (i54 == i55)
              match ← ((do
                if i56 then (do
                  pure .br57)
                else (do
                  throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 60 .panic))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
              | .br57 => (do
                let i62 ← pure i53.ptr
                let i63 ← pure i41.ptr
                let i64 ← Zig.callM (Zig.ptrProject i62 (·.elem 1 i54))
                let i65 ← Zig.callM (Zig.ptrProject i63 (·.elem 1 i54))
                let i66 ← Zig.callM (Zig.ptrLe i64 i63)
                let i67 ← Zig.callM (Zig.ptrLe i65 i62)
                let i68 ← pure (i66 || i67)
                match ← ((do
                  if i68 then (do
                    pure .br69)
                  else (do
                    throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 72 .panic))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
                | .br69 => (do
                  let _i74 ← Zig.callM (Zig.memcpy 1 1 1 i41.ptr i62 i41.len i53.len)
                  let i75 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
                  let i76 ← pure (i75)
                  let _i77 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_round p0 i76)
                  let i78 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
                  let _i79 ← Zig.store (α := BitVec 8) 1 i78 (0 : BitVec 8)
                  pure .br4)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        else (do
          pure .br4))
      | e => pure e) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
    | .br4 => (do
      match ← ((do
        Zig.loop (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.loop83 p0 p1) crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.again83) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
      | .br82 => (do
        let i111 ← pure ((← get).off)
        let i112 ← pure p1.ptr
        let i113 ← Zig.callM (Zig.ptrProject i112 (·.elem 1 i111))
        let i114 ← pure p1.len
        let i115 ← pure (Zig.le false i111 i114)
        match ← ((do
          if i115 then (do
            pure .br116)
          else (do
            throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 119 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
        | .br116 => (do
          let i121 ← Zig.sub false i114 i111 (safe := false)
          let i122 ← pure p1.len
          let i123 ← pure (Zig.le false i114 i122)
          match ← ((do
            if i123 then (do
              pure .br124)
            else (do
              throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 127 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
          | .br124 => (do
            let i129 ← Zig.callM (Zig.checkSliceEnd p1.len i111 i121 0 >>= fun _ => pure (⟨i113, i121⟩ : Zig.Slice))
            let i130 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
            let i131 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
            let i132 ← Zig.load (BitVec 8) 1 i131
            let i133 ← pure i129.len
            let i134 ← pure (i130)
            let i135 ← Zig.intCast false false 64 i132 (safe := false)
            let i136 ← Zig.callM (Zig.ptrProject i134 (·.elem 1 i135))
            let i137 ← Zig.add false i135 i133 (safe := false)
            let i138 ← pure (Zig.le false i137 (64 : BitVec 64))
            match ← ((do
              if i138 then (do
                pure .br139)
              else (do
                throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 142 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
            | .br139 => (do
              let i144 ← Zig.callM (Zig.checkSliceEnd (64 : BitVec 64) i135 i133 0 >>= fun _ => pure (⟨i136, i133⟩ : Zig.Slice))
              let i145 ← pure i144.len
              let i146 ← pure i129.len
              let i147 ← pure (i145 == i146)
              match ← ((do
                if i147 then (do
                  pure .br148)
                else (do
                  throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 151 .panic))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
              | .br148 => (do
                let i153 ← pure i129.ptr
                let i154 ← pure i144.ptr
                let i155 ← Zig.callM (Zig.ptrProject i153 (·.elem 1 i145))
                let i156 ← Zig.callM (Zig.ptrProject i154 (·.elem 1 i145))
                let i157 ← Zig.callM (Zig.ptrLe i155 i154)
                let i158 ← Zig.callM (Zig.ptrLe i156 i153)
                let i159 ← pure (i157 || i158)
                match ← ((do
                  if i159 then (do
                    pure .br160)
                  else (do
                    throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 163 .panic))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
                | .br160 => (do
                  let _i165 ← Zig.callM (Zig.memcpy 1 1 1 i144.ptr i153 i144.len i129.len)
                  let i166 ← Zig.callM (Zig.ptrProject p0 (·.add 104))
                  let i167 ← Zig.load (BitVec 8) 1 i166
                  let i168 ← pure ((← get).off)
                  let i169 ← pure p1.ptr
                  let i170 ← Zig.callM (Zig.ptrProject i169 (·.elem 1 i168))
                  let i171 ← pure p1.len
                  let i172 ← pure (Zig.le false i168 i171)
                  match ← ((do
                    if i172 then (do
                      pure .br173)
                    else (do
                      throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 176 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
                  | .br173 => (do
                    let i178 ← Zig.sub false i171 i168 (safe := false)
                    let i179 ← pure p1.len
                    let i180 ← pure (Zig.le false i171 i179)
                    match ← ((do
                      if i180 then (do
                        pure .br181)
                      else (do
                        throw (.site crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals 184 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit) with
                    | .br181 => (do
                      let i186 ← Zig.callM (Zig.checkSliceEnd p1.len i168 i178 0 >>= fun _ => pure (⟨i170, i178⟩ : Zig.Slice))
                      let i187 ← pure i186.len
                      let i188 ← Zig.intCast false false 8 i187
                      let i189 ← Zig.add false i167 i188
                      let _i190 ← Zig.store (α := BitVec 8) 1 i166 i189
                      let i191 ← Zig.callM (Zig.ptrProject p0 (·.add 32))
                      let i192 ← Zig.load (BitVec 64) 8 i191
                      let i193 ← pure p1.len
                      let i194 ← pure (i193)
                      let i195 ← Zig.add false i192 i194
                      let _i196 ← Zig.store (α := BitVec 64) 8 i191 i195
                      pure .ret)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateExit).run' (default : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_updateLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update.loop83 crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update

structure crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hashLocals where
  d : Zig.Ptr
  deriving Inhabited

inductive crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hashExit where
  | ret

def crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hash (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_Options) : Zig.MemM (Unit) := do
  let s2 ← Zig.allocStack 112 16
  let e ← ((do
    let i2 ← pure (← get).d
    let i3 ← Zig.callR (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_init ({  } : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_Options))
    let _i4 ← Zig.storeBytes i2 16 i3
    let _i5 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update i2 p0)
    let _i6 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final i2 p1)
    pure .ret) : Zig.MM crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hashLocals crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hashExit).run' { (default : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hashLocals) with d := s2 }
  Zig.free s2
  match e with
  | .ret => pure ()

attribute [zig_run] crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hash

structure math_rotr__anon_73568ece3220Locals where
  deriving Inhabited

inductive math_rotr__anon_73568ece3220Exit where
  | ret (v : BitVec 64)

def math_rotr__anon_73568ece3220 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.mod false p1 (64 : BitVec 64)
    let i3 ← Zig.intCast false false 6 i2
    let i4 ← pure (Zig.shr false p0 i3)
    let i5 ← pure (~~~i3)
    let i6 ← pure (Zig.addWrap (1 : BitVec 6) i5)
    let i7 ← pure (Zig.shl p0 i6)
    let i8 ← pure (i4 ||| i7)
    pure (.ret i8)) : Zig.M math_rotr__anon_73568ece3220Locals math_rotr__anon_73568ece3220Exit).run' (default : math_rotr__anon_73568ece3220Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_rotr__anon_73568ece3220

structure crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals where
  s : Zig.Ptr
  i : BitVec 64
  v : Zig.Ptr
  local4316 : BitVec 64
  deriving Inhabited

inductive crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit where
  | ret
  | br15
  | br28
  | br33 (v : BitVec 64)
  | br8
  | br6
  | br54
  | br63
  | br72
  | br82
  | br92
  | br103
  | br115
  | br125
  | br136
  | br47
  | br45
  | br156
  | br208
  | br260
  | br312
  | br364
  | br416
  | br468
  | br520
  | br572
  | br624
  | br676
  | br728
  | br780
  | br832
  | br884
  | br936
  | br988
  | br1040
  | br1092
  | br1144
  | br1196
  | br1248
  | br1300
  | br1352
  | br1404
  | br1456
  | br1508
  | br1560
  | br1612
  | br1664
  | br1716
  | br1768
  | br1820
  | br1872
  | br1924
  | br1976
  | br2028
  | br2080
  | br2132
  | br2184
  | br2236
  | br2288
  | br2340
  | br2392
  | br2444
  | br2496
  | br2548
  | br2600
  | br2652
  | br2704
  | br2756
  | br2808
  | br2860
  | br2912
  | br2964
  | br3016
  | br3068
  | br3120
  | br3172
  | br3224
  | br3276
  | br3328
  | br3380
  | br3432
  | br3484
  | br3536
  | br3588
  | br3640
  | br3692
  | br3744
  | br3796
  | br3848
  | br3900
  | br3952
  | br4004
  | br4056
  | br4108
  | br4160
  | br4212
  | br4264
  | br4323
  | br4320
  | rep7
  | rep46
  | rep4321

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.again4321 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit → Bool
  | .rep4321 => true
  | _ => false

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.again46 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit → Bool
  | .rep46 => true
  | _ => false

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.again7 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit → Bool
  | .rep7 => true
  | _ => false

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop4321 (i4318 : Zig.Ptr) (i4319 : Vector (BitVec 64) 8) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  Zig.callM Zig.tick
  let i4322 ← pure ((← get).local4316)
  match ← ((do
    let i4324 ← pure (i4322)
    let i4325 ← pure (Zig.lt false i4324 (8 : BitVec 64))
    if i4325 then (do
      let i4327 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i4322) >>= fun _ => Zig.callM (Zig.ptrProject i4318 (·.elem 8 i4322))
      let i4328 ← Zig.callR (Zig.vindex i4319 i4322)
      let i4329 ← Zig.load (BitVec 64) 8 i4327
      let i4330 ← pure (Zig.addWrap i4329 i4328)
      let _i4331 ← Zig.store (α := BitVec 64) 8 i4327 i4330
      pure .br4323)
    else (do
      pure .br4320)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br4323 => (do
    let i4334 ← Zig.add false i4322 (1 : BitVec 64) (safe := false)
    let _i4335 ← modify (fun s => { s with local4316 := i4334 })
    pure .rep4321)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46 (i2 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i48 ← pure ((← get).i)
    let i49 ← pure (i48)
    let i50 ← pure (Zig.lt false i49 (80 : BitVec 64))
    if i50 then (do
      let i52 ← pure ((← get).i)
      let i53 ← pure (Zig.lt false i52 (80 : BitVec 64))
      match ← ((do
        if i53 then (do
          pure .br54)
        else (do
          throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 57 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br54 => (do
        let i59 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i52) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 8 i52))
        let i60 ← pure ((← get).i)
        let i61 ← Zig.sub false i60 (16 : BitVec 64)
        let i62 ← pure (Zig.lt false i61 (80 : BitVec 64))
        match ← ((do
          if i62 then (do
            pure .br63)
          else (do
            throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 66 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br63 => (do
          let i68 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i61 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i61))
          let i69 ← pure ((← get).i)
          let i70 ← Zig.sub false i69 (7 : BitVec 64)
          let i71 ← pure (Zig.lt false i70 (80 : BitVec 64))
          match ← ((do
            if i71 then (do
              pure .br72)
            else (do
              throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 75 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br72 => (do
            let i77 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i70 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i70))
            let i78 ← pure (Zig.addWrap i68 i77)
            let i79 ← pure ((← get).i)
            let i80 ← Zig.sub false i79 (15 : BitVec 64)
            let i81 ← pure (Zig.lt false i80 (80 : BitVec 64))
            match ← ((do
              if i81 then (do
                pure .br82)
              else (do
                throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 85 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br82 => (do
              let i87 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i80 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i80))
              let i88 ← Zig.callR (math_rotr__anon_73568ece3220 i87 (1 : BitVec 64))
              let i89 ← pure ((← get).i)
              let i90 ← Zig.sub false i89 (15 : BitVec 64)
              let i91 ← pure (Zig.lt false i90 (80 : BitVec 64))
              match ← ((do
                if i91 then (do
                  pure .br92)
                else (do
                  throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 95 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
              | .br92 => (do
                let i97 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i90 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i90))
                let i98 ← Zig.callR (math_rotr__anon_73568ece3220 i97 (8 : BitVec 64))
                let i99 ← pure (i88 ^^^ i98)
                let i100 ← pure ((← get).i)
                let i101 ← Zig.sub false i100 (15 : BitVec 64)
                let i102 ← pure (Zig.lt false i101 (80 : BitVec 64))
                match ← ((do
                  if i102 then (do
                    pure .br103)
                  else (do
                    throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 106 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
                | .br103 => (do
                  let i108 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i101 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i101))
                  let i109 ← pure (Zig.shr false i108 (7 : BitVec 6))
                  let i110 ← pure (i99 ^^^ i109)
                  let i111 ← pure (Zig.addWrap i78 i110)
                  let i112 ← pure ((← get).i)
                  let i113 ← Zig.sub false i112 (2 : BitVec 64)
                  let i114 ← pure (Zig.lt false i113 (80 : BitVec 64))
                  match ← ((do
                    if i114 then (do
                      pure .br115)
                    else (do
                      throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 118 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
                  | .br115 => (do
                    let i120 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i113 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i113))
                    let i121 ← Zig.callR (math_rotr__anon_73568ece3220 i120 (19 : BitVec 64))
                    let i122 ← pure ((← get).i)
                    let i123 ← Zig.sub false i122 (2 : BitVec 64)
                    let i124 ← pure (Zig.lt false i123 (80 : BitVec 64))
                    match ← ((do
                      if i124 then (do
                        pure .br125)
                      else (do
                        throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 128 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
                    | .br125 => (do
                      let i130 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i123 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i123))
                      let i131 ← Zig.callR (math_rotr__anon_73568ece3220 i130 (61 : BitVec 64))
                      let i132 ← pure (i121 ^^^ i131)
                      let i133 ← pure ((← get).i)
                      let i134 ← Zig.sub false i133 (2 : BitVec 64)
                      let i135 ← pure (Zig.lt false i134 (80 : BitVec 64))
                      match ← ((do
                        if i135 then (do
                          pure .br136)
                        else (do
                          throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 139 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
                      | .br136 => (do
                        let i141 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i134 >>= fun _ => Zig.load (BitVec 64) 8 (i2.elem 8 i134))
                        let i142 ← pure (Zig.shr false i141 (6 : BitVec 6))
                        let i143 ← pure (i132 ^^^ i142)
                        let i144 ← pure (Zig.addWrap i111 i143)
                        let _i145 ← Zig.store (α := BitVec 64) 8 i59 i144
                        let i146 ← pure ((← get).i)
                        let i147 ← Zig.add false i146 (1 : BitVec 64)
                        let _i148 ← modify (fun s => { s with i := i147 })
                        pure .br47)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br45)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br47 => (do
    pure .rep46)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7 (p1 : Zig.Ptr) (i2 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure (i9)
    let i11 ← pure (Zig.lt false i10 (16 : BitVec 64))
    if i11 then (do
      let i13 ← pure ((← get).i)
      let i14 ← pure (Zig.lt false i13 (80 : BitVec 64))
      match ← ((do
        if i14 then (do
          pure .br15)
        else (do
          throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 18 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br15 => (do
        let i20 ← Zig.callM (Zig.checkIndex (80 : BitVec 64) i13) >>= fun _ => Zig.callM (Zig.ptrProject i2 (·.elem 8 i13))
        let i21 ← pure ((← get).i)
        let i22 ← Zig.mul false i21 (8 : BitVec 64)
        let i23 ← pure (p1)
        let i24 ← Zig.callM (Zig.ptrProject i23 (·.elem 1 i22))
        let i25 ← Zig.add false i22 (8 : BitVec 64) (safe := false)
        let i26 ← pure (i24)
        let i27 ← pure (Zig.le false i25 (128 : BitVec 64))
        match ← ((do
          if i27 then (do
            pure .br28)
          else (do
            throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals 31 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br28 => (do
          match ← ((do
            let i34 ← Zig.load (Vector (BitVec 8) 8) 1 i26
            let i35 ← (pure (Zig.BitCast.ofLanes (i34)) : Zig.Result (BitVec 64))
            let i36 ← pure (Zig.byteSwap i35)
            pure (.br33 i36)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br33 v33 => (do
            let _i38 ← Zig.store (α := BitVec 64) 8 i20 v33
            let i39 ← pure ((← get).i)
            let i40 ← Zig.add false i39 (1 : BitVec 64)
            let _i41 ← modify (fun s => { s with i := i40 })
            pure .br8)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part4004 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i4005 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i4006 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i4007 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i4008 ← Zig.callR (math_rotr__anon_73568ece3220 i4007 (14 : BitVec 64))
    let i4009 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i4010 ← Zig.callR (math_rotr__anon_73568ece3220 i4009 (18 : BitVec 64))
    let i4011 ← pure (i4008 ^^^ i4010)
    let i4012 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i4013 ← Zig.callR (math_rotr__anon_73568ece3220 i4012 (41 : BitVec 64))
    let i4014 ← pure (i4011 ^^^ i4013)
    let i4015 ← pure (Zig.addWrap i4006 i4014)
    let i4016 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i4017 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i4018 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i4019 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i4020 ← pure (i4018 ^^^ i4019)
    let i4021 ← pure (i4017 &&& i4020)
    let i4022 ← pure (i4016 ^^^ i4021)
    let i4023 ← pure (Zig.addWrap i4015 i4022)
    let i4024 ← pure (Zig.addWrap i4023 (4368137639120453308 : BitVec 64))
    let i4025 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (74 : BitVec 64)))
    let i4026 ← pure (Zig.addWrap i4024 i4025)
    let _i4027 ← Zig.store (α := BitVec 64) 8 i4005 i4026
    let i4028 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i4029 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i4030 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i4031 ← pure (Zig.addWrap i4029 i4030)
    let _i4032 ← Zig.store (α := BitVec 64) 8 i4028 i4031
    let i4033 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i4034 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i4035 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i4036 ← Zig.callR (math_rotr__anon_73568ece3220 i4035 (28 : BitVec 64))
    let i4037 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i4038 ← Zig.callR (math_rotr__anon_73568ece3220 i4037 (34 : BitVec 64))
    let i4039 ← pure (i4036 ^^^ i4038)
    let i4040 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i4041 ← Zig.callR (math_rotr__anon_73568ece3220 i4040 (39 : BitVec 64))
    let i4042 ← pure (i4039 ^^^ i4041)
    let i4043 ← pure (Zig.addWrap i4034 i4042)
    let i4044 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i4045 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i4046 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i4047 ← pure (i4045 ||| i4046)
    let i4048 ← pure (i4044 &&& i4047)
    let i4049 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i4050 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i4051 ← pure (i4049 &&& i4050)
    let i4052 ← pure (i4048 ||| i4051)
    let i4053 ← pure (Zig.addWrap i4043 i4052)
    let _i4054 ← Zig.store (α := BitVec 64) 8 i4033 i4053
    pure .br4004) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br4004 => (do
    match ← ((do
      let i4057 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i4058 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i4059 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i4060 ← Zig.callR (math_rotr__anon_73568ece3220 i4059 (14 : BitVec 64))
      let i4061 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i4062 ← Zig.callR (math_rotr__anon_73568ece3220 i4061 (18 : BitVec 64))
      let i4063 ← pure (i4060 ^^^ i4062)
      let i4064 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i4065 ← Zig.callR (math_rotr__anon_73568ece3220 i4064 (41 : BitVec 64))
      let i4066 ← pure (i4063 ^^^ i4065)
      let i4067 ← pure (Zig.addWrap i4058 i4066)
      let i4068 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i4069 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i4070 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i4071 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i4072 ← pure (i4070 ^^^ i4071)
      let i4073 ← pure (i4069 &&& i4072)
      let i4074 ← pure (i4068 ^^^ i4073)
      let i4075 ← pure (Zig.addWrap i4067 i4074)
      let i4076 ← pure (Zig.addWrap i4075 (4836135668995329356 : BitVec 64))
      let i4077 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (75 : BitVec 64)))
      let i4078 ← pure (Zig.addWrap i4076 i4077)
      let _i4079 ← Zig.store (α := BitVec 64) 8 i4057 i4078
      let i4080 ← pure i152
      let i4081 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i4082 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i4083 ← pure (Zig.addWrap i4081 i4082)
      let _i4084 ← Zig.store (α := BitVec 64) 8 i4080 i4083
      let i4085 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i4086 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i4087 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i4088 ← Zig.callR (math_rotr__anon_73568ece3220 i4087 (28 : BitVec 64))
      let i4089 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i4090 ← Zig.callR (math_rotr__anon_73568ece3220 i4089 (34 : BitVec 64))
      let i4091 ← pure (i4088 ^^^ i4090)
      let i4092 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i4093 ← Zig.callR (math_rotr__anon_73568ece3220 i4092 (39 : BitVec 64))
      let i4094 ← pure (i4091 ^^^ i4093)
      let i4095 ← pure (Zig.addWrap i4086 i4094)
      let i4096 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i4097 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i4098 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i4099 ← pure (i4097 ||| i4098)
      let i4100 ← pure (i4096 &&& i4099)
      let i4101 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i4102 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i4103 ← pure (i4101 &&& i4102)
      let i4104 ← pure (i4100 ||| i4103)
      let i4105 ← pure (Zig.addWrap i4095 i4104)
      let _i4106 ← Zig.store (α := BitVec 64) 8 i4085 i4105
      pure .br4056) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br4056 => (do
      match ← ((do
        let i4109 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i4110 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i4111 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i4112 ← Zig.callR (math_rotr__anon_73568ece3220 i4111 (14 : BitVec 64))
        let i4113 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i4114 ← Zig.callR (math_rotr__anon_73568ece3220 i4113 (18 : BitVec 64))
        let i4115 ← pure (i4112 ^^^ i4114)
        let i4116 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i4117 ← Zig.callR (math_rotr__anon_73568ece3220 i4116 (41 : BitVec 64))
        let i4118 ← pure (i4115 ^^^ i4117)
        let i4119 ← pure (Zig.addWrap i4110 i4118)
        let i4120 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i4121 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i4122 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i4123 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i4124 ← pure (i4122 ^^^ i4123)
        let i4125 ← pure (i4121 &&& i4124)
        let i4126 ← pure (i4120 ^^^ i4125)
        let i4127 ← pure (Zig.addWrap i4119 i4126)
        let i4128 ← pure (Zig.addWrap i4127 (5532061633213252278 : BitVec 64))
        let i4129 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (76 : BitVec 64)))
        let i4130 ← pure (Zig.addWrap i4128 i4129)
        let _i4131 ← Zig.store (α := BitVec 64) 8 i4109 i4130
        let i4132 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i4133 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i4134 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i4135 ← pure (Zig.addWrap i4133 i4134)
        let _i4136 ← Zig.store (α := BitVec 64) 8 i4132 i4135
        let i4137 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i4138 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i4139 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i4140 ← Zig.callR (math_rotr__anon_73568ece3220 i4139 (28 : BitVec 64))
        let i4141 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i4142 ← Zig.callR (math_rotr__anon_73568ece3220 i4141 (34 : BitVec 64))
        let i4143 ← pure (i4140 ^^^ i4142)
        let i4144 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i4145 ← Zig.callR (math_rotr__anon_73568ece3220 i4144 (39 : BitVec 64))
        let i4146 ← pure (i4143 ^^^ i4145)
        let i4147 ← pure (Zig.addWrap i4138 i4146)
        let i4148 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i4149 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i4150 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i4151 ← pure (i4149 ||| i4150)
        let i4152 ← pure (i4148 &&& i4151)
        let i4153 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i4154 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i4155 ← pure (i4153 &&& i4154)
        let i4156 ← pure (i4152 ||| i4155)
        let i4157 ← pure (Zig.addWrap i4147 i4156)
        let _i4158 ← Zig.store (α := BitVec 64) 8 i4137 i4157
        pure .br4108) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br4108 => (do
        match ← ((do
          let i4161 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i4162 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i4163 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i4164 ← Zig.callR (math_rotr__anon_73568ece3220 i4163 (14 : BitVec 64))
          let i4165 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i4166 ← Zig.callR (math_rotr__anon_73568ece3220 i4165 (18 : BitVec 64))
          let i4167 ← pure (i4164 ^^^ i4166)
          let i4168 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i4169 ← Zig.callR (math_rotr__anon_73568ece3220 i4168 (41 : BitVec 64))
          let i4170 ← pure (i4167 ^^^ i4169)
          let i4171 ← pure (Zig.addWrap i4162 i4170)
          let i4172 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i4173 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i4174 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i4175 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i4176 ← pure (i4174 ^^^ i4175)
          let i4177 ← pure (i4173 &&& i4176)
          let i4178 ← pure (i4172 ^^^ i4177)
          let i4179 ← pure (Zig.addWrap i4171 i4178)
          let i4180 ← pure (Zig.addWrap i4179 (6448918945643986474 : BitVec 64))
          let i4181 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (77 : BitVec 64)))
          let i4182 ← pure (Zig.addWrap i4180 i4181)
          let _i4183 ← Zig.store (α := BitVec 64) 8 i4161 i4182
          let i4184 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i4185 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i4186 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i4187 ← pure (Zig.addWrap i4185 i4186)
          let _i4188 ← Zig.store (α := BitVec 64) 8 i4184 i4187
          let i4189 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i4190 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i4191 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i4192 ← Zig.callR (math_rotr__anon_73568ece3220 i4191 (28 : BitVec 64))
          let i4193 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i4194 ← Zig.callR (math_rotr__anon_73568ece3220 i4193 (34 : BitVec 64))
          let i4195 ← pure (i4192 ^^^ i4194)
          let i4196 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i4197 ← Zig.callR (math_rotr__anon_73568ece3220 i4196 (39 : BitVec 64))
          let i4198 ← pure (i4195 ^^^ i4197)
          let i4199 ← pure (Zig.addWrap i4190 i4198)
          let i4200 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i4201 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i4202 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i4203 ← pure (i4201 ||| i4202)
          let i4204 ← pure (i4200 &&& i4203)
          let i4205 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i4206 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i4207 ← pure (i4205 &&& i4206)
          let i4208 ← pure (i4204 ||| i4207)
          let i4209 ← pure (Zig.addWrap i4199 i4208)
          let _i4210 ← Zig.store (α := BitVec 64) 8 i4189 i4209
          pure .br4160) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br4160 => (do
          match ← ((do
            let i4213 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i4214 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i4215 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i4216 ← Zig.callR (math_rotr__anon_73568ece3220 i4215 (14 : BitVec 64))
            let i4217 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i4218 ← Zig.callR (math_rotr__anon_73568ece3220 i4217 (18 : BitVec 64))
            let i4219 ← pure (i4216 ^^^ i4218)
            let i4220 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i4221 ← Zig.callR (math_rotr__anon_73568ece3220 i4220 (41 : BitVec 64))
            let i4222 ← pure (i4219 ^^^ i4221)
            let i4223 ← pure (Zig.addWrap i4214 i4222)
            let i4224 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i4225 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i4226 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i4227 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i4228 ← pure (i4226 ^^^ i4227)
            let i4229 ← pure (i4225 &&& i4228)
            let i4230 ← pure (i4224 ^^^ i4229)
            let i4231 ← pure (Zig.addWrap i4223 i4230)
            let i4232 ← pure (Zig.addWrap i4231 (6902733635092675308 : BitVec 64))
            let i4233 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (78 : BitVec 64)))
            let i4234 ← pure (Zig.addWrap i4232 i4233)
            let _i4235 ← Zig.store (α := BitVec 64) 8 i4213 i4234
            let i4236 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i4237 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i4238 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i4239 ← pure (Zig.addWrap i4237 i4238)
            let _i4240 ← Zig.store (α := BitVec 64) 8 i4236 i4239
            let i4241 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i4242 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i4243 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i4244 ← Zig.callR (math_rotr__anon_73568ece3220 i4243 (28 : BitVec 64))
            let i4245 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i4246 ← Zig.callR (math_rotr__anon_73568ece3220 i4245 (34 : BitVec 64))
            let i4247 ← pure (i4244 ^^^ i4246)
            let i4248 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i4249 ← Zig.callR (math_rotr__anon_73568ece3220 i4248 (39 : BitVec 64))
            let i4250 ← pure (i4247 ^^^ i4249)
            let i4251 ← pure (Zig.addWrap i4242 i4250)
            let i4252 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i4253 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i4254 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i4255 ← pure (i4253 ||| i4254)
            let i4256 ← pure (i4252 &&& i4255)
            let i4257 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i4258 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i4259 ← pure (i4257 &&& i4258)
            let i4260 ← pure (i4256 ||| i4259)
            let i4261 ← pure (Zig.addWrap i4251 i4260)
            let _i4262 ← Zig.store (α := BitVec 64) 8 i4241 i4261
            pure .br4212) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br4212 => (do
            match ← ((do
              let i4265 ← pure i152
              let i4266 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i4267 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i4268 ← Zig.callR (math_rotr__anon_73568ece3220 i4267 (14 : BitVec 64))
              let i4269 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i4270 ← Zig.callR (math_rotr__anon_73568ece3220 i4269 (18 : BitVec 64))
              let i4271 ← pure (i4268 ^^^ i4270)
              let i4272 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i4273 ← Zig.callR (math_rotr__anon_73568ece3220 i4272 (41 : BitVec 64))
              let i4274 ← pure (i4271 ^^^ i4273)
              let i4275 ← pure (Zig.addWrap i4266 i4274)
              let i4276 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i4277 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i4278 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i4279 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i4280 ← pure (i4278 ^^^ i4279)
              let i4281 ← pure (i4277 &&& i4280)
              let i4282 ← pure (i4276 ^^^ i4281)
              let i4283 ← pure (Zig.addWrap i4275 i4282)
              let i4284 ← pure (Zig.addWrap i4283 (7801388544844847127 : BitVec 64))
              let i4285 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (79 : BitVec 64)))
              let i4286 ← pure (Zig.addWrap i4284 i4285)
              let _i4287 ← Zig.store (α := BitVec 64) 8 i4265 i4286
              let i4288 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i4289 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i4290 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i4291 ← pure (Zig.addWrap i4289 i4290)
              let _i4292 ← Zig.store (α := BitVec 64) 8 i4288 i4291
              let i4293 ← pure i152
              let i4294 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i4295 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i4296 ← Zig.callR (math_rotr__anon_73568ece3220 i4295 (28 : BitVec 64))
              let i4297 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i4298 ← Zig.callR (math_rotr__anon_73568ece3220 i4297 (34 : BitVec 64))
              let i4299 ← pure (i4296 ^^^ i4298)
              let i4300 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i4301 ← Zig.callR (math_rotr__anon_73568ece3220 i4300 (39 : BitVec 64))
              let i4302 ← pure (i4299 ^^^ i4301)
              let i4303 ← pure (Zig.addWrap i4294 i4302)
              let i4304 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i4305 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i4306 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i4307 ← pure (i4305 ||| i4306)
              let i4308 ← pure (i4304 &&& i4307)
              let i4309 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i4310 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i4311 ← pure (i4309 &&& i4310)
              let i4312 ← pure (i4308 ||| i4311)
              let i4313 ← pure (Zig.addWrap i4303 i4312)
              let _i4314 ← Zig.store (α := BitVec 64) 8 i4293 i4313
              pure .br4264) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br4264 => (do
              let _i4317 ← modify (fun s => { s with local4316 := (0 : BitVec 64) })
              let i4318 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
              let i4319 ← Zig.load (Vector (BitVec 64) 8) 8 i152
              match ← ((do
                Zig.loop (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop4321 i4318 i4319) crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.again4321) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
              | .br4320 => (do
                pure .ret)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3692 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i3693 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i3694 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i3695 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3696 ← Zig.callR (math_rotr__anon_73568ece3220 i3695 (14 : BitVec 64))
    let i3697 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3698 ← Zig.callR (math_rotr__anon_73568ece3220 i3697 (18 : BitVec 64))
    let i3699 ← pure (i3696 ^^^ i3698)
    let i3700 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3701 ← Zig.callR (math_rotr__anon_73568ece3220 i3700 (41 : BitVec 64))
    let i3702 ← pure (i3699 ^^^ i3701)
    let i3703 ← pure (Zig.addWrap i3694 i3702)
    let i3704 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3705 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3706 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i3707 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3708 ← pure (i3706 ^^^ i3707)
    let i3709 ← pure (i3705 &&& i3708)
    let i3710 ← pure (i3704 ^^^ i3709)
    let i3711 ← pure (Zig.addWrap i3703 i3710)
    let i3712 ← pure (Zig.addWrap i3711 (500013540394364858 : BitVec 64))
    let i3713 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (68 : BitVec 64)))
    let i3714 ← pure (Zig.addWrap i3712 i3713)
    let _i3715 ← Zig.store (α := BitVec 64) 8 i3693 i3714
    let i3716 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i3717 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i3718 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i3719 ← pure (Zig.addWrap i3717 i3718)
    let _i3720 ← Zig.store (α := BitVec 64) 8 i3716 i3719
    let i3721 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i3722 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i3723 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3724 ← Zig.callR (math_rotr__anon_73568ece3220 i3723 (28 : BitVec 64))
    let i3725 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3726 ← Zig.callR (math_rotr__anon_73568ece3220 i3725 (34 : BitVec 64))
    let i3727 ← pure (i3724 ^^^ i3726)
    let i3728 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3729 ← Zig.callR (math_rotr__anon_73568ece3220 i3728 (39 : BitVec 64))
    let i3730 ← pure (i3727 ^^^ i3729)
    let i3731 ← pure (Zig.addWrap i3722 i3730)
    let i3732 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3733 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i3734 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3735 ← pure (i3733 ||| i3734)
    let i3736 ← pure (i3732 &&& i3735)
    let i3737 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i3738 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3739 ← pure (i3737 &&& i3738)
    let i3740 ← pure (i3736 ||| i3739)
    let i3741 ← pure (Zig.addWrap i3731 i3740)
    let _i3742 ← Zig.store (α := BitVec 64) 8 i3721 i3741
    pure .br3692) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br3692 => (do
    match ← ((do
      let i3745 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i3746 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i3747 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3748 ← Zig.callR (math_rotr__anon_73568ece3220 i3747 (14 : BitVec 64))
      let i3749 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3750 ← Zig.callR (math_rotr__anon_73568ece3220 i3749 (18 : BitVec 64))
      let i3751 ← pure (i3748 ^^^ i3750)
      let i3752 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3753 ← Zig.callR (math_rotr__anon_73568ece3220 i3752 (41 : BitVec 64))
      let i3754 ← pure (i3751 ^^^ i3753)
      let i3755 ← pure (Zig.addWrap i3746 i3754)
      let i3756 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3757 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3758 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i3759 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3760 ← pure (i3758 ^^^ i3759)
      let i3761 ← pure (i3757 &&& i3760)
      let i3762 ← pure (i3756 ^^^ i3761)
      let i3763 ← pure (Zig.addWrap i3755 i3762)
      let i3764 ← pure (Zig.addWrap i3763 (748580250866718886 : BitVec 64))
      let i3765 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (69 : BitVec 64)))
      let i3766 ← pure (Zig.addWrap i3764 i3765)
      let _i3767 ← Zig.store (α := BitVec 64) 8 i3745 i3766
      let i3768 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i3769 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i3770 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i3771 ← pure (Zig.addWrap i3769 i3770)
      let _i3772 ← Zig.store (α := BitVec 64) 8 i3768 i3771
      let i3773 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i3774 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i3775 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3776 ← Zig.callR (math_rotr__anon_73568ece3220 i3775 (28 : BitVec 64))
      let i3777 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3778 ← Zig.callR (math_rotr__anon_73568ece3220 i3777 (34 : BitVec 64))
      let i3779 ← pure (i3776 ^^^ i3778)
      let i3780 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3781 ← Zig.callR (math_rotr__anon_73568ece3220 i3780 (39 : BitVec 64))
      let i3782 ← pure (i3779 ^^^ i3781)
      let i3783 ← pure (Zig.addWrap i3774 i3782)
      let i3784 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3785 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i3786 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3787 ← pure (i3785 ||| i3786)
      let i3788 ← pure (i3784 &&& i3787)
      let i3789 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i3790 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3791 ← pure (i3789 &&& i3790)
      let i3792 ← pure (i3788 ||| i3791)
      let i3793 ← pure (Zig.addWrap i3783 i3792)
      let _i3794 ← Zig.store (α := BitVec 64) 8 i3773 i3793
      pure .br3744) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br3744 => (do
      match ← ((do
        let i3797 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i3798 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i3799 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3800 ← Zig.callR (math_rotr__anon_73568ece3220 i3799 (14 : BitVec 64))
        let i3801 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3802 ← Zig.callR (math_rotr__anon_73568ece3220 i3801 (18 : BitVec 64))
        let i3803 ← pure (i3800 ^^^ i3802)
        let i3804 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3805 ← Zig.callR (math_rotr__anon_73568ece3220 i3804 (41 : BitVec 64))
        let i3806 ← pure (i3803 ^^^ i3805)
        let i3807 ← pure (Zig.addWrap i3798 i3806)
        let i3808 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3809 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3810 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i3811 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3812 ← pure (i3810 ^^^ i3811)
        let i3813 ← pure (i3809 &&& i3812)
        let i3814 ← pure (i3808 ^^^ i3813)
        let i3815 ← pure (Zig.addWrap i3807 i3814)
        let i3816 ← pure (Zig.addWrap i3815 (1242879168328830382 : BitVec 64))
        let i3817 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (70 : BitVec 64)))
        let i3818 ← pure (Zig.addWrap i3816 i3817)
        let _i3819 ← Zig.store (α := BitVec 64) 8 i3797 i3818
        let i3820 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i3821 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i3822 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i3823 ← pure (Zig.addWrap i3821 i3822)
        let _i3824 ← Zig.store (α := BitVec 64) 8 i3820 i3823
        let i3825 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i3826 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i3827 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3828 ← Zig.callR (math_rotr__anon_73568ece3220 i3827 (28 : BitVec 64))
        let i3829 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3830 ← Zig.callR (math_rotr__anon_73568ece3220 i3829 (34 : BitVec 64))
        let i3831 ← pure (i3828 ^^^ i3830)
        let i3832 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3833 ← Zig.callR (math_rotr__anon_73568ece3220 i3832 (39 : BitVec 64))
        let i3834 ← pure (i3831 ^^^ i3833)
        let i3835 ← pure (Zig.addWrap i3826 i3834)
        let i3836 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3837 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i3838 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3839 ← pure (i3837 ||| i3838)
        let i3840 ← pure (i3836 &&& i3839)
        let i3841 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i3842 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3843 ← pure (i3841 &&& i3842)
        let i3844 ← pure (i3840 ||| i3843)
        let i3845 ← pure (Zig.addWrap i3835 i3844)
        let _i3846 ← Zig.store (α := BitVec 64) 8 i3825 i3845
        pure .br3796) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br3796 => (do
        match ← ((do
          let i3849 ← pure i152
          let i3850 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i3851 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3852 ← Zig.callR (math_rotr__anon_73568ece3220 i3851 (14 : BitVec 64))
          let i3853 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3854 ← Zig.callR (math_rotr__anon_73568ece3220 i3853 (18 : BitVec 64))
          let i3855 ← pure (i3852 ^^^ i3854)
          let i3856 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3857 ← Zig.callR (math_rotr__anon_73568ece3220 i3856 (41 : BitVec 64))
          let i3858 ← pure (i3855 ^^^ i3857)
          let i3859 ← pure (Zig.addWrap i3850 i3858)
          let i3860 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3861 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3862 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i3863 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3864 ← pure (i3862 ^^^ i3863)
          let i3865 ← pure (i3861 &&& i3864)
          let i3866 ← pure (i3860 ^^^ i3865)
          let i3867 ← pure (Zig.addWrap i3859 i3866)
          let i3868 ← pure (Zig.addWrap i3867 (1977374033974150939 : BitVec 64))
          let i3869 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (71 : BitVec 64)))
          let i3870 ← pure (Zig.addWrap i3868 i3869)
          let _i3871 ← Zig.store (α := BitVec 64) 8 i3849 i3870
          let i3872 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i3873 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i3874 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i3875 ← pure (Zig.addWrap i3873 i3874)
          let _i3876 ← Zig.store (α := BitVec 64) 8 i3872 i3875
          let i3877 ← pure i152
          let i3878 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i3879 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3880 ← Zig.callR (math_rotr__anon_73568ece3220 i3879 (28 : BitVec 64))
          let i3881 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3882 ← Zig.callR (math_rotr__anon_73568ece3220 i3881 (34 : BitVec 64))
          let i3883 ← pure (i3880 ^^^ i3882)
          let i3884 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3885 ← Zig.callR (math_rotr__anon_73568ece3220 i3884 (39 : BitVec 64))
          let i3886 ← pure (i3883 ^^^ i3885)
          let i3887 ← pure (Zig.addWrap i3878 i3886)
          let i3888 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3889 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i3890 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3891 ← pure (i3889 ||| i3890)
          let i3892 ← pure (i3888 &&& i3891)
          let i3893 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i3894 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3895 ← pure (i3893 &&& i3894)
          let i3896 ← pure (i3892 ||| i3895)
          let i3897 ← pure (Zig.addWrap i3887 i3896)
          let _i3898 ← Zig.store (α := BitVec 64) 8 i3877 i3897
          pure .br3848) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br3848 => (do
          match ← ((do
            let i3901 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i3902 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i3903 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3904 ← Zig.callR (math_rotr__anon_73568ece3220 i3903 (14 : BitVec 64))
            let i3905 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3906 ← Zig.callR (math_rotr__anon_73568ece3220 i3905 (18 : BitVec 64))
            let i3907 ← pure (i3904 ^^^ i3906)
            let i3908 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3909 ← Zig.callR (math_rotr__anon_73568ece3220 i3908 (41 : BitVec 64))
            let i3910 ← pure (i3907 ^^^ i3909)
            let i3911 ← pure (Zig.addWrap i3902 i3910)
            let i3912 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3913 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3914 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i3915 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3916 ← pure (i3914 ^^^ i3915)
            let i3917 ← pure (i3913 &&& i3916)
            let i3918 ← pure (i3912 ^^^ i3917)
            let i3919 ← pure (Zig.addWrap i3911 i3918)
            let i3920 ← pure (Zig.addWrap i3919 (2944078676154940804 : BitVec 64))
            let i3921 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (72 : BitVec 64)))
            let i3922 ← pure (Zig.addWrap i3920 i3921)
            let _i3923 ← Zig.store (α := BitVec 64) 8 i3901 i3922
            let i3924 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i3925 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i3926 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i3927 ← pure (Zig.addWrap i3925 i3926)
            let _i3928 ← Zig.store (α := BitVec 64) 8 i3924 i3927
            let i3929 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i3930 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i3931 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3932 ← Zig.callR (math_rotr__anon_73568ece3220 i3931 (28 : BitVec 64))
            let i3933 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3934 ← Zig.callR (math_rotr__anon_73568ece3220 i3933 (34 : BitVec 64))
            let i3935 ← pure (i3932 ^^^ i3934)
            let i3936 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3937 ← Zig.callR (math_rotr__anon_73568ece3220 i3936 (39 : BitVec 64))
            let i3938 ← pure (i3935 ^^^ i3937)
            let i3939 ← pure (Zig.addWrap i3930 i3938)
            let i3940 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3941 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i3942 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3943 ← pure (i3941 ||| i3942)
            let i3944 ← pure (i3940 &&& i3943)
            let i3945 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i3946 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3947 ← pure (i3945 &&& i3946)
            let i3948 ← pure (i3944 ||| i3947)
            let i3949 ← pure (Zig.addWrap i3939 i3948)
            let _i3950 ← Zig.store (α := BitVec 64) 8 i3929 i3949
            pure .br3900) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br3900 => (do
            match ← ((do
              let i3953 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i3954 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i3955 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3956 ← Zig.callR (math_rotr__anon_73568ece3220 i3955 (14 : BitVec 64))
              let i3957 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3958 ← Zig.callR (math_rotr__anon_73568ece3220 i3957 (18 : BitVec 64))
              let i3959 ← pure (i3956 ^^^ i3958)
              let i3960 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3961 ← Zig.callR (math_rotr__anon_73568ece3220 i3960 (41 : BitVec 64))
              let i3962 ← pure (i3959 ^^^ i3961)
              let i3963 ← pure (Zig.addWrap i3954 i3962)
              let i3964 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3965 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3966 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i3967 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3968 ← pure (i3966 ^^^ i3967)
              let i3969 ← pure (i3965 &&& i3968)
              let i3970 ← pure (i3964 ^^^ i3969)
              let i3971 ← pure (Zig.addWrap i3963 i3970)
              let i3972 ← pure (Zig.addWrap i3971 (3659926193048069267 : BitVec 64))
              let i3973 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (73 : BitVec 64)))
              let i3974 ← pure (Zig.addWrap i3972 i3973)
              let _i3975 ← Zig.store (α := BitVec 64) 8 i3953 i3974
              let i3976 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i3977 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i3978 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i3979 ← pure (Zig.addWrap i3977 i3978)
              let _i3980 ← Zig.store (α := BitVec 64) 8 i3976 i3979
              let i3981 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i3982 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i3983 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3984 ← Zig.callR (math_rotr__anon_73568ece3220 i3983 (28 : BitVec 64))
              let i3985 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3986 ← Zig.callR (math_rotr__anon_73568ece3220 i3985 (34 : BitVec 64))
              let i3987 ← pure (i3984 ^^^ i3986)
              let i3988 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3989 ← Zig.callR (math_rotr__anon_73568ece3220 i3988 (39 : BitVec 64))
              let i3990 ← pure (i3987 ^^^ i3989)
              let i3991 ← pure (Zig.addWrap i3982 i3990)
              let i3992 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3993 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i3994 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3995 ← pure (i3993 ||| i3994)
              let i3996 ← pure (i3992 &&& i3995)
              let i3997 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i3998 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3999 ← pure (i3997 &&& i3998)
              let i4000 ← pure (i3996 ||| i3999)
              let i4001 ← pure (Zig.addWrap i3991 i4000)
              let _i4002 ← Zig.store (α := BitVec 64) 8 i3981 i4001
              pure .br3952) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br3952 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part4004 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3380 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i3381 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i3382 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i3383 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3384 ← Zig.callR (math_rotr__anon_73568ece3220 i3383 (14 : BitVec 64))
    let i3385 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3386 ← Zig.callR (math_rotr__anon_73568ece3220 i3385 (18 : BitVec 64))
    let i3387 ← pure (i3384 ^^^ i3386)
    let i3388 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3389 ← Zig.callR (math_rotr__anon_73568ece3220 i3388 (41 : BitVec 64))
    let i3390 ← pure (i3387 ^^^ i3389)
    let i3391 ← pure (Zig.addWrap i3382 i3390)
    let i3392 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3393 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3394 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i3395 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3396 ← pure (i3394 ^^^ i3395)
    let i3397 ← pure (i3393 &&& i3396)
    let i3398 ← pure (i3392 ^^^ i3397)
    let i3399 ← pure (Zig.addWrap i3391 i3398)
    let i3400 ← pure (Zig.addWrap i3399 (13761210420658862357 : BitVec 64))
    let i3401 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (62 : BitVec 64)))
    let i3402 ← pure (Zig.addWrap i3400 i3401)
    let _i3403 ← Zig.store (α := BitVec 64) 8 i3381 i3402
    let i3404 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i3405 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i3406 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i3407 ← pure (Zig.addWrap i3405 i3406)
    let _i3408 ← Zig.store (α := BitVec 64) 8 i3404 i3407
    let i3409 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i3410 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i3411 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3412 ← Zig.callR (math_rotr__anon_73568ece3220 i3411 (28 : BitVec 64))
    let i3413 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3414 ← Zig.callR (math_rotr__anon_73568ece3220 i3413 (34 : BitVec 64))
    let i3415 ← pure (i3412 ^^^ i3414)
    let i3416 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3417 ← Zig.callR (math_rotr__anon_73568ece3220 i3416 (39 : BitVec 64))
    let i3418 ← pure (i3415 ^^^ i3417)
    let i3419 ← pure (Zig.addWrap i3410 i3418)
    let i3420 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3421 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i3422 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3423 ← pure (i3421 ||| i3422)
    let i3424 ← pure (i3420 &&& i3423)
    let i3425 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i3426 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3427 ← pure (i3425 &&& i3426)
    let i3428 ← pure (i3424 ||| i3427)
    let i3429 ← pure (Zig.addWrap i3419 i3428)
    let _i3430 ← Zig.store (α := BitVec 64) 8 i3409 i3429
    pure .br3380) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br3380 => (do
    match ← ((do
      let i3433 ← pure i152
      let i3434 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i3435 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3436 ← Zig.callR (math_rotr__anon_73568ece3220 i3435 (14 : BitVec 64))
      let i3437 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3438 ← Zig.callR (math_rotr__anon_73568ece3220 i3437 (18 : BitVec 64))
      let i3439 ← pure (i3436 ^^^ i3438)
      let i3440 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3441 ← Zig.callR (math_rotr__anon_73568ece3220 i3440 (41 : BitVec 64))
      let i3442 ← pure (i3439 ^^^ i3441)
      let i3443 ← pure (Zig.addWrap i3434 i3442)
      let i3444 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3445 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3446 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i3447 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3448 ← pure (i3446 ^^^ i3447)
      let i3449 ← pure (i3445 &&& i3448)
      let i3450 ← pure (i3444 ^^^ i3449)
      let i3451 ← pure (Zig.addWrap i3443 i3450)
      let i3452 ← pure (Zig.addWrap i3451 (14299343276471374635 : BitVec 64))
      let i3453 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (63 : BitVec 64)))
      let i3454 ← pure (Zig.addWrap i3452 i3453)
      let _i3455 ← Zig.store (α := BitVec 64) 8 i3433 i3454
      let i3456 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i3457 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i3458 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i3459 ← pure (Zig.addWrap i3457 i3458)
      let _i3460 ← Zig.store (α := BitVec 64) 8 i3456 i3459
      let i3461 ← pure i152
      let i3462 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i3463 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3464 ← Zig.callR (math_rotr__anon_73568ece3220 i3463 (28 : BitVec 64))
      let i3465 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3466 ← Zig.callR (math_rotr__anon_73568ece3220 i3465 (34 : BitVec 64))
      let i3467 ← pure (i3464 ^^^ i3466)
      let i3468 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3469 ← Zig.callR (math_rotr__anon_73568ece3220 i3468 (39 : BitVec 64))
      let i3470 ← pure (i3467 ^^^ i3469)
      let i3471 ← pure (Zig.addWrap i3462 i3470)
      let i3472 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3473 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i3474 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3475 ← pure (i3473 ||| i3474)
      let i3476 ← pure (i3472 &&& i3475)
      let i3477 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i3478 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3479 ← pure (i3477 &&& i3478)
      let i3480 ← pure (i3476 ||| i3479)
      let i3481 ← pure (Zig.addWrap i3471 i3480)
      let _i3482 ← Zig.store (α := BitVec 64) 8 i3461 i3481
      pure .br3432) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br3432 => (do
      match ← ((do
        let i3485 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i3486 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i3487 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3488 ← Zig.callR (math_rotr__anon_73568ece3220 i3487 (14 : BitVec 64))
        let i3489 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3490 ← Zig.callR (math_rotr__anon_73568ece3220 i3489 (18 : BitVec 64))
        let i3491 ← pure (i3488 ^^^ i3490)
        let i3492 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3493 ← Zig.callR (math_rotr__anon_73568ece3220 i3492 (41 : BitVec 64))
        let i3494 ← pure (i3491 ^^^ i3493)
        let i3495 ← pure (Zig.addWrap i3486 i3494)
        let i3496 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3497 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3498 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i3499 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3500 ← pure (i3498 ^^^ i3499)
        let i3501 ← pure (i3497 &&& i3500)
        let i3502 ← pure (i3496 ^^^ i3501)
        let i3503 ← pure (Zig.addWrap i3495 i3502)
        let i3504 ← pure (Zig.addWrap i3503 (14566680578165727644 : BitVec 64))
        let i3505 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (64 : BitVec 64)))
        let i3506 ← pure (Zig.addWrap i3504 i3505)
        let _i3507 ← Zig.store (α := BitVec 64) 8 i3485 i3506
        let i3508 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i3509 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i3510 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i3511 ← pure (Zig.addWrap i3509 i3510)
        let _i3512 ← Zig.store (α := BitVec 64) 8 i3508 i3511
        let i3513 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i3514 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i3515 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3516 ← Zig.callR (math_rotr__anon_73568ece3220 i3515 (28 : BitVec 64))
        let i3517 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3518 ← Zig.callR (math_rotr__anon_73568ece3220 i3517 (34 : BitVec 64))
        let i3519 ← pure (i3516 ^^^ i3518)
        let i3520 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3521 ← Zig.callR (math_rotr__anon_73568ece3220 i3520 (39 : BitVec 64))
        let i3522 ← pure (i3519 ^^^ i3521)
        let i3523 ← pure (Zig.addWrap i3514 i3522)
        let i3524 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3525 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i3526 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3527 ← pure (i3525 ||| i3526)
        let i3528 ← pure (i3524 &&& i3527)
        let i3529 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i3530 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3531 ← pure (i3529 &&& i3530)
        let i3532 ← pure (i3528 ||| i3531)
        let i3533 ← pure (Zig.addWrap i3523 i3532)
        let _i3534 ← Zig.store (α := BitVec 64) 8 i3513 i3533
        pure .br3484) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br3484 => (do
        match ← ((do
          let i3537 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i3538 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i3539 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3540 ← Zig.callR (math_rotr__anon_73568ece3220 i3539 (14 : BitVec 64))
          let i3541 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3542 ← Zig.callR (math_rotr__anon_73568ece3220 i3541 (18 : BitVec 64))
          let i3543 ← pure (i3540 ^^^ i3542)
          let i3544 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3545 ← Zig.callR (math_rotr__anon_73568ece3220 i3544 (41 : BitVec 64))
          let i3546 ← pure (i3543 ^^^ i3545)
          let i3547 ← pure (Zig.addWrap i3538 i3546)
          let i3548 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3549 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3550 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i3551 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3552 ← pure (i3550 ^^^ i3551)
          let i3553 ← pure (i3549 &&& i3552)
          let i3554 ← pure (i3548 ^^^ i3553)
          let i3555 ← pure (Zig.addWrap i3547 i3554)
          let i3556 ← pure (Zig.addWrap i3555 (15097957966210449927 : BitVec 64))
          let i3557 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (65 : BitVec 64)))
          let i3558 ← pure (Zig.addWrap i3556 i3557)
          let _i3559 ← Zig.store (α := BitVec 64) 8 i3537 i3558
          let i3560 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i3561 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i3562 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i3563 ← pure (Zig.addWrap i3561 i3562)
          let _i3564 ← Zig.store (α := BitVec 64) 8 i3560 i3563
          let i3565 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i3566 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i3567 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3568 ← Zig.callR (math_rotr__anon_73568ece3220 i3567 (28 : BitVec 64))
          let i3569 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3570 ← Zig.callR (math_rotr__anon_73568ece3220 i3569 (34 : BitVec 64))
          let i3571 ← pure (i3568 ^^^ i3570)
          let i3572 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3573 ← Zig.callR (math_rotr__anon_73568ece3220 i3572 (39 : BitVec 64))
          let i3574 ← pure (i3571 ^^^ i3573)
          let i3575 ← pure (Zig.addWrap i3566 i3574)
          let i3576 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3577 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i3578 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3579 ← pure (i3577 ||| i3578)
          let i3580 ← pure (i3576 &&& i3579)
          let i3581 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i3582 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3583 ← pure (i3581 &&& i3582)
          let i3584 ← pure (i3580 ||| i3583)
          let i3585 ← pure (Zig.addWrap i3575 i3584)
          let _i3586 ← Zig.store (α := BitVec 64) 8 i3565 i3585
          pure .br3536) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br3536 => (do
          match ← ((do
            let i3589 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i3590 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i3591 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3592 ← Zig.callR (math_rotr__anon_73568ece3220 i3591 (14 : BitVec 64))
            let i3593 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3594 ← Zig.callR (math_rotr__anon_73568ece3220 i3593 (18 : BitVec 64))
            let i3595 ← pure (i3592 ^^^ i3594)
            let i3596 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3597 ← Zig.callR (math_rotr__anon_73568ece3220 i3596 (41 : BitVec 64))
            let i3598 ← pure (i3595 ^^^ i3597)
            let i3599 ← pure (Zig.addWrap i3590 i3598)
            let i3600 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3601 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3602 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i3603 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3604 ← pure (i3602 ^^^ i3603)
            let i3605 ← pure (i3601 &&& i3604)
            let i3606 ← pure (i3600 ^^^ i3605)
            let i3607 ← pure (Zig.addWrap i3599 i3606)
            let i3608 ← pure (Zig.addWrap i3607 (16922976911328602910 : BitVec 64))
            let i3609 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (66 : BitVec 64)))
            let i3610 ← pure (Zig.addWrap i3608 i3609)
            let _i3611 ← Zig.store (α := BitVec 64) 8 i3589 i3610
            let i3612 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i3613 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i3614 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i3615 ← pure (Zig.addWrap i3613 i3614)
            let _i3616 ← Zig.store (α := BitVec 64) 8 i3612 i3615
            let i3617 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i3618 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i3619 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3620 ← Zig.callR (math_rotr__anon_73568ece3220 i3619 (28 : BitVec 64))
            let i3621 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3622 ← Zig.callR (math_rotr__anon_73568ece3220 i3621 (34 : BitVec 64))
            let i3623 ← pure (i3620 ^^^ i3622)
            let i3624 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3625 ← Zig.callR (math_rotr__anon_73568ece3220 i3624 (39 : BitVec 64))
            let i3626 ← pure (i3623 ^^^ i3625)
            let i3627 ← pure (Zig.addWrap i3618 i3626)
            let i3628 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3629 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i3630 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3631 ← pure (i3629 ||| i3630)
            let i3632 ← pure (i3628 &&& i3631)
            let i3633 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i3634 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3635 ← pure (i3633 &&& i3634)
            let i3636 ← pure (i3632 ||| i3635)
            let i3637 ← pure (Zig.addWrap i3627 i3636)
            let _i3638 ← Zig.store (α := BitVec 64) 8 i3617 i3637
            pure .br3588) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br3588 => (do
            match ← ((do
              let i3641 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i3642 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i3643 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3644 ← Zig.callR (math_rotr__anon_73568ece3220 i3643 (14 : BitVec 64))
              let i3645 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3646 ← Zig.callR (math_rotr__anon_73568ece3220 i3645 (18 : BitVec 64))
              let i3647 ← pure (i3644 ^^^ i3646)
              let i3648 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3649 ← Zig.callR (math_rotr__anon_73568ece3220 i3648 (41 : BitVec 64))
              let i3650 ← pure (i3647 ^^^ i3649)
              let i3651 ← pure (Zig.addWrap i3642 i3650)
              let i3652 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3653 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3654 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i3655 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3656 ← pure (i3654 ^^^ i3655)
              let i3657 ← pure (i3653 &&& i3656)
              let i3658 ← pure (i3652 ^^^ i3657)
              let i3659 ← pure (Zig.addWrap i3651 i3658)
              let i3660 ← pure (Zig.addWrap i3659 (17689382322260857208 : BitVec 64))
              let i3661 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (67 : BitVec 64)))
              let i3662 ← pure (Zig.addWrap i3660 i3661)
              let _i3663 ← Zig.store (α := BitVec 64) 8 i3641 i3662
              let i3664 ← pure i152
              let i3665 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i3666 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i3667 ← pure (Zig.addWrap i3665 i3666)
              let _i3668 ← Zig.store (α := BitVec 64) 8 i3664 i3667
              let i3669 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i3670 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i3671 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3672 ← Zig.callR (math_rotr__anon_73568ece3220 i3671 (28 : BitVec 64))
              let i3673 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3674 ← Zig.callR (math_rotr__anon_73568ece3220 i3673 (34 : BitVec 64))
              let i3675 ← pure (i3672 ^^^ i3674)
              let i3676 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3677 ← Zig.callR (math_rotr__anon_73568ece3220 i3676 (39 : BitVec 64))
              let i3678 ← pure (i3675 ^^^ i3677)
              let i3679 ← pure (Zig.addWrap i3670 i3678)
              let i3680 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3681 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i3682 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3683 ← pure (i3681 ||| i3682)
              let i3684 ← pure (i3680 &&& i3683)
              let i3685 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i3686 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3687 ← pure (i3685 &&& i3686)
              let i3688 ← pure (i3684 ||| i3687)
              let i3689 ← pure (Zig.addWrap i3679 i3688)
              let _i3690 ← Zig.store (α := BitVec 64) 8 i3669 i3689
              pure .br3640) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br3640 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3692 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3068 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i3069 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i3070 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i3071 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3072 ← Zig.callR (math_rotr__anon_73568ece3220 i3071 (14 : BitVec 64))
    let i3073 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3074 ← Zig.callR (math_rotr__anon_73568ece3220 i3073 (18 : BitVec 64))
    let i3075 ← pure (i3072 ^^^ i3074)
    let i3076 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3077 ← Zig.callR (math_rotr__anon_73568ece3220 i3076 (41 : BitVec 64))
    let i3078 ← pure (i3075 ^^^ i3077)
    let i3079 ← pure (Zig.addWrap i3070 i3078)
    let i3080 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3081 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i3082 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i3083 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i3084 ← pure (i3082 ^^^ i3083)
    let i3085 ← pure (i3081 &&& i3084)
    let i3086 ← pure (i3080 ^^^ i3085)
    let i3087 ← pure (Zig.addWrap i3079 i3086)
    let i3088 ← pure (Zig.addWrap i3087 (8399075790359081724 : BitVec 64))
    let i3089 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (56 : BitVec 64)))
    let i3090 ← pure (Zig.addWrap i3088 i3089)
    let _i3091 ← Zig.store (α := BitVec 64) 8 i3069 i3090
    let i3092 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i3093 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i3094 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i3095 ← pure (Zig.addWrap i3093 i3094)
    let _i3096 ← Zig.store (α := BitVec 64) 8 i3092 i3095
    let i3097 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i3098 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i3099 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3100 ← Zig.callR (math_rotr__anon_73568ece3220 i3099 (28 : BitVec 64))
    let i3101 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3102 ← Zig.callR (math_rotr__anon_73568ece3220 i3101 (34 : BitVec 64))
    let i3103 ← pure (i3100 ^^^ i3102)
    let i3104 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3105 ← Zig.callR (math_rotr__anon_73568ece3220 i3104 (39 : BitVec 64))
    let i3106 ← pure (i3103 ^^^ i3105)
    let i3107 ← pure (Zig.addWrap i3098 i3106)
    let i3108 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i3109 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i3110 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3111 ← pure (i3109 ||| i3110)
    let i3112 ← pure (i3108 &&& i3111)
    let i3113 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i3114 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i3115 ← pure (i3113 &&& i3114)
    let i3116 ← pure (i3112 ||| i3115)
    let i3117 ← pure (Zig.addWrap i3107 i3116)
    let _i3118 ← Zig.store (α := BitVec 64) 8 i3097 i3117
    pure .br3068) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br3068 => (do
    match ← ((do
      let i3121 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i3122 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i3123 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3124 ← Zig.callR (math_rotr__anon_73568ece3220 i3123 (14 : BitVec 64))
      let i3125 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3126 ← Zig.callR (math_rotr__anon_73568ece3220 i3125 (18 : BitVec 64))
      let i3127 ← pure (i3124 ^^^ i3126)
      let i3128 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3129 ← Zig.callR (math_rotr__anon_73568ece3220 i3128 (41 : BitVec 64))
      let i3130 ← pure (i3127 ^^^ i3129)
      let i3131 ← pure (Zig.addWrap i3122 i3130)
      let i3132 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3133 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i3134 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i3135 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i3136 ← pure (i3134 ^^^ i3135)
      let i3137 ← pure (i3133 &&& i3136)
      let i3138 ← pure (i3132 ^^^ i3137)
      let i3139 ← pure (Zig.addWrap i3131 i3138)
      let i3140 ← pure (Zig.addWrap i3139 (8693463985226723168 : BitVec 64))
      let i3141 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (57 : BitVec 64)))
      let i3142 ← pure (Zig.addWrap i3140 i3141)
      let _i3143 ← Zig.store (α := BitVec 64) 8 i3121 i3142
      let i3144 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i3145 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i3146 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i3147 ← pure (Zig.addWrap i3145 i3146)
      let _i3148 ← Zig.store (α := BitVec 64) 8 i3144 i3147
      let i3149 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i3150 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i3151 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3152 ← Zig.callR (math_rotr__anon_73568ece3220 i3151 (28 : BitVec 64))
      let i3153 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3154 ← Zig.callR (math_rotr__anon_73568ece3220 i3153 (34 : BitVec 64))
      let i3155 ← pure (i3152 ^^^ i3154)
      let i3156 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3157 ← Zig.callR (math_rotr__anon_73568ece3220 i3156 (39 : BitVec 64))
      let i3158 ← pure (i3155 ^^^ i3157)
      let i3159 ← pure (Zig.addWrap i3150 i3158)
      let i3160 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i3161 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i3162 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3163 ← pure (i3161 ||| i3162)
      let i3164 ← pure (i3160 &&& i3163)
      let i3165 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i3166 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i3167 ← pure (i3165 &&& i3166)
      let i3168 ← pure (i3164 ||| i3167)
      let i3169 ← pure (Zig.addWrap i3159 i3168)
      let _i3170 ← Zig.store (α := BitVec 64) 8 i3149 i3169
      pure .br3120) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br3120 => (do
      match ← ((do
        let i3173 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i3174 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i3175 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3176 ← Zig.callR (math_rotr__anon_73568ece3220 i3175 (14 : BitVec 64))
        let i3177 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3178 ← Zig.callR (math_rotr__anon_73568ece3220 i3177 (18 : BitVec 64))
        let i3179 ← pure (i3176 ^^^ i3178)
        let i3180 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3181 ← Zig.callR (math_rotr__anon_73568ece3220 i3180 (41 : BitVec 64))
        let i3182 ← pure (i3179 ^^^ i3181)
        let i3183 ← pure (Zig.addWrap i3174 i3182)
        let i3184 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3185 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i3186 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i3187 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i3188 ← pure (i3186 ^^^ i3187)
        let i3189 ← pure (i3185 &&& i3188)
        let i3190 ← pure (i3184 ^^^ i3189)
        let i3191 ← pure (Zig.addWrap i3183 i3190)
        let i3192 ← pure (Zig.addWrap i3191 (9568029438360202098 : BitVec 64))
        let i3193 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (58 : BitVec 64)))
        let i3194 ← pure (Zig.addWrap i3192 i3193)
        let _i3195 ← Zig.store (α := BitVec 64) 8 i3173 i3194
        let i3196 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i3197 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i3198 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i3199 ← pure (Zig.addWrap i3197 i3198)
        let _i3200 ← Zig.store (α := BitVec 64) 8 i3196 i3199
        let i3201 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i3202 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i3203 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3204 ← Zig.callR (math_rotr__anon_73568ece3220 i3203 (28 : BitVec 64))
        let i3205 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3206 ← Zig.callR (math_rotr__anon_73568ece3220 i3205 (34 : BitVec 64))
        let i3207 ← pure (i3204 ^^^ i3206)
        let i3208 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3209 ← Zig.callR (math_rotr__anon_73568ece3220 i3208 (39 : BitVec 64))
        let i3210 ← pure (i3207 ^^^ i3209)
        let i3211 ← pure (Zig.addWrap i3202 i3210)
        let i3212 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i3213 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i3214 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3215 ← pure (i3213 ||| i3214)
        let i3216 ← pure (i3212 &&& i3215)
        let i3217 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i3218 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i3219 ← pure (i3217 &&& i3218)
        let i3220 ← pure (i3216 ||| i3219)
        let i3221 ← pure (Zig.addWrap i3211 i3220)
        let _i3222 ← Zig.store (α := BitVec 64) 8 i3201 i3221
        pure .br3172) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br3172 => (do
        match ← ((do
          let i3225 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i3226 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i3227 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3228 ← Zig.callR (math_rotr__anon_73568ece3220 i3227 (14 : BitVec 64))
          let i3229 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3230 ← Zig.callR (math_rotr__anon_73568ece3220 i3229 (18 : BitVec 64))
          let i3231 ← pure (i3228 ^^^ i3230)
          let i3232 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3233 ← Zig.callR (math_rotr__anon_73568ece3220 i3232 (41 : BitVec 64))
          let i3234 ← pure (i3231 ^^^ i3233)
          let i3235 ← pure (Zig.addWrap i3226 i3234)
          let i3236 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3237 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i3238 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i3239 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i3240 ← pure (i3238 ^^^ i3239)
          let i3241 ← pure (i3237 &&& i3240)
          let i3242 ← pure (i3236 ^^^ i3241)
          let i3243 ← pure (Zig.addWrap i3235 i3242)
          let i3244 ← pure (Zig.addWrap i3243 (10144078919501101548 : BitVec 64))
          let i3245 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (59 : BitVec 64)))
          let i3246 ← pure (Zig.addWrap i3244 i3245)
          let _i3247 ← Zig.store (α := BitVec 64) 8 i3225 i3246
          let i3248 ← pure i152
          let i3249 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i3250 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i3251 ← pure (Zig.addWrap i3249 i3250)
          let _i3252 ← Zig.store (α := BitVec 64) 8 i3248 i3251
          let i3253 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i3254 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i3255 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3256 ← Zig.callR (math_rotr__anon_73568ece3220 i3255 (28 : BitVec 64))
          let i3257 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3258 ← Zig.callR (math_rotr__anon_73568ece3220 i3257 (34 : BitVec 64))
          let i3259 ← pure (i3256 ^^^ i3258)
          let i3260 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3261 ← Zig.callR (math_rotr__anon_73568ece3220 i3260 (39 : BitVec 64))
          let i3262 ← pure (i3259 ^^^ i3261)
          let i3263 ← pure (Zig.addWrap i3254 i3262)
          let i3264 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i3265 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i3266 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3267 ← pure (i3265 ||| i3266)
          let i3268 ← pure (i3264 &&& i3267)
          let i3269 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i3270 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i3271 ← pure (i3269 &&& i3270)
          let i3272 ← pure (i3268 ||| i3271)
          let i3273 ← pure (Zig.addWrap i3263 i3272)
          let _i3274 ← Zig.store (α := BitVec 64) 8 i3253 i3273
          pure .br3224) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br3224 => (do
          match ← ((do
            let i3277 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i3278 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i3279 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3280 ← Zig.callR (math_rotr__anon_73568ece3220 i3279 (14 : BitVec 64))
            let i3281 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3282 ← Zig.callR (math_rotr__anon_73568ece3220 i3281 (18 : BitVec 64))
            let i3283 ← pure (i3280 ^^^ i3282)
            let i3284 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3285 ← Zig.callR (math_rotr__anon_73568ece3220 i3284 (41 : BitVec 64))
            let i3286 ← pure (i3283 ^^^ i3285)
            let i3287 ← pure (Zig.addWrap i3278 i3286)
            let i3288 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3289 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i3290 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i3291 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3292 ← pure (i3290 ^^^ i3291)
            let i3293 ← pure (i3289 &&& i3292)
            let i3294 ← pure (i3288 ^^^ i3293)
            let i3295 ← pure (Zig.addWrap i3287 i3294)
            let i3296 ← pure (Zig.addWrap i3295 (10430055236837252648 : BitVec 64))
            let i3297 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (60 : BitVec 64)))
            let i3298 ← pure (Zig.addWrap i3296 i3297)
            let _i3299 ← Zig.store (α := BitVec 64) 8 i3277 i3298
            let i3300 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i3301 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i3302 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i3303 ← pure (Zig.addWrap i3301 i3302)
            let _i3304 ← Zig.store (α := BitVec 64) 8 i3300 i3303
            let i3305 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i3306 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i3307 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3308 ← Zig.callR (math_rotr__anon_73568ece3220 i3307 (28 : BitVec 64))
            let i3309 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3310 ← Zig.callR (math_rotr__anon_73568ece3220 i3309 (34 : BitVec 64))
            let i3311 ← pure (i3308 ^^^ i3310)
            let i3312 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3313 ← Zig.callR (math_rotr__anon_73568ece3220 i3312 (39 : BitVec 64))
            let i3314 ← pure (i3311 ^^^ i3313)
            let i3315 ← pure (Zig.addWrap i3306 i3314)
            let i3316 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3317 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i3318 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3319 ← pure (i3317 ||| i3318)
            let i3320 ← pure (i3316 &&& i3319)
            let i3321 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i3322 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i3323 ← pure (i3321 &&& i3322)
            let i3324 ← pure (i3320 ||| i3323)
            let i3325 ← pure (Zig.addWrap i3315 i3324)
            let _i3326 ← Zig.store (α := BitVec 64) 8 i3305 i3325
            pure .br3276) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br3276 => (do
            match ← ((do
              let i3329 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i3330 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i3331 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3332 ← Zig.callR (math_rotr__anon_73568ece3220 i3331 (14 : BitVec 64))
              let i3333 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3334 ← Zig.callR (math_rotr__anon_73568ece3220 i3333 (18 : BitVec 64))
              let i3335 ← pure (i3332 ^^^ i3334)
              let i3336 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3337 ← Zig.callR (math_rotr__anon_73568ece3220 i3336 (41 : BitVec 64))
              let i3338 ← pure (i3335 ^^^ i3337)
              let i3339 ← pure (Zig.addWrap i3330 i3338)
              let i3340 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3341 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3342 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i3343 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3344 ← pure (i3342 ^^^ i3343)
              let i3345 ← pure (i3341 &&& i3344)
              let i3346 ← pure (i3340 ^^^ i3345)
              let i3347 ← pure (Zig.addWrap i3339 i3346)
              let i3348 ← pure (Zig.addWrap i3347 (11840083180663258601 : BitVec 64))
              let i3349 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (61 : BitVec 64)))
              let i3350 ← pure (Zig.addWrap i3348 i3349)
              let _i3351 ← Zig.store (α := BitVec 64) 8 i3329 i3350
              let i3352 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i3353 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i3354 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i3355 ← pure (Zig.addWrap i3353 i3354)
              let _i3356 ← Zig.store (α := BitVec 64) 8 i3352 i3355
              let i3357 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i3358 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i3359 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3360 ← Zig.callR (math_rotr__anon_73568ece3220 i3359 (28 : BitVec 64))
              let i3361 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3362 ← Zig.callR (math_rotr__anon_73568ece3220 i3361 (34 : BitVec 64))
              let i3363 ← pure (i3360 ^^^ i3362)
              let i3364 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3365 ← Zig.callR (math_rotr__anon_73568ece3220 i3364 (39 : BitVec 64))
              let i3366 ← pure (i3363 ^^^ i3365)
              let i3367 ← pure (Zig.addWrap i3358 i3366)
              let i3368 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3369 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i3370 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3371 ← pure (i3369 ||| i3370)
              let i3372 ← pure (i3368 &&& i3371)
              let i3373 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i3374 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3375 ← pure (i3373 &&& i3374)
              let i3376 ← pure (i3372 ||| i3375)
              let i3377 ← pure (Zig.addWrap i3367 i3376)
              let _i3378 ← Zig.store (α := BitVec 64) 8 i3357 i3377
              pure .br3328) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br3328 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3380 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2756 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i2757 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i2758 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i2759 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2760 ← Zig.callR (math_rotr__anon_73568ece3220 i2759 (14 : BitVec 64))
    let i2761 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2762 ← Zig.callR (math_rotr__anon_73568ece3220 i2761 (18 : BitVec 64))
    let i2763 ← pure (i2760 ^^^ i2762)
    let i2764 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2765 ← Zig.callR (math_rotr__anon_73568ece3220 i2764 (41 : BitVec 64))
    let i2766 ← pure (i2763 ^^^ i2765)
    let i2767 ← pure (Zig.addWrap i2758 i2766)
    let i2768 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2769 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2770 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i2771 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2772 ← pure (i2770 ^^^ i2771)
    let i2773 ← pure (i2769 &&& i2772)
    let i2774 ← pure (i2768 ^^^ i2773)
    let i2775 ← pure (Zig.addWrap i2767 i2774)
    let i2776 ← pure (Zig.addWrap i2775 (2830643537854262169 : BitVec 64))
    let i2777 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (50 : BitVec 64)))
    let i2778 ← pure (Zig.addWrap i2776 i2777)
    let _i2779 ← Zig.store (α := BitVec 64) 8 i2757 i2778
    let i2780 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i2781 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i2782 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i2783 ← pure (Zig.addWrap i2781 i2782)
    let _i2784 ← Zig.store (α := BitVec 64) 8 i2780 i2783
    let i2785 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i2786 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i2787 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2788 ← Zig.callR (math_rotr__anon_73568ece3220 i2787 (28 : BitVec 64))
    let i2789 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2790 ← Zig.callR (math_rotr__anon_73568ece3220 i2789 (34 : BitVec 64))
    let i2791 ← pure (i2788 ^^^ i2790)
    let i2792 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2793 ← Zig.callR (math_rotr__anon_73568ece3220 i2792 (39 : BitVec 64))
    let i2794 ← pure (i2791 ^^^ i2793)
    let i2795 ← pure (Zig.addWrap i2786 i2794)
    let i2796 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2797 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i2798 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2799 ← pure (i2797 ||| i2798)
    let i2800 ← pure (i2796 &&& i2799)
    let i2801 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i2802 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2803 ← pure (i2801 &&& i2802)
    let i2804 ← pure (i2800 ||| i2803)
    let i2805 ← pure (Zig.addWrap i2795 i2804)
    let _i2806 ← Zig.store (α := BitVec 64) 8 i2785 i2805
    pure .br2756) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br2756 => (do
    match ← ((do
      let i2809 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i2810 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i2811 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2812 ← Zig.callR (math_rotr__anon_73568ece3220 i2811 (14 : BitVec 64))
      let i2813 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2814 ← Zig.callR (math_rotr__anon_73568ece3220 i2813 (18 : BitVec 64))
      let i2815 ← pure (i2812 ^^^ i2814)
      let i2816 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2817 ← Zig.callR (math_rotr__anon_73568ece3220 i2816 (41 : BitVec 64))
      let i2818 ← pure (i2815 ^^^ i2817)
      let i2819 ← pure (Zig.addWrap i2810 i2818)
      let i2820 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2821 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2822 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i2823 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2824 ← pure (i2822 ^^^ i2823)
      let i2825 ← pure (i2821 &&& i2824)
      let i2826 ← pure (i2820 ^^^ i2825)
      let i2827 ← pure (Zig.addWrap i2819 i2826)
      let i2828 ← pure (Zig.addWrap i2827 (3796741975233480872 : BitVec 64))
      let i2829 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (51 : BitVec 64)))
      let i2830 ← pure (Zig.addWrap i2828 i2829)
      let _i2831 ← Zig.store (α := BitVec 64) 8 i2809 i2830
      let i2832 ← pure i152
      let i2833 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i2834 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i2835 ← pure (Zig.addWrap i2833 i2834)
      let _i2836 ← Zig.store (α := BitVec 64) 8 i2832 i2835
      let i2837 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i2838 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i2839 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2840 ← Zig.callR (math_rotr__anon_73568ece3220 i2839 (28 : BitVec 64))
      let i2841 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2842 ← Zig.callR (math_rotr__anon_73568ece3220 i2841 (34 : BitVec 64))
      let i2843 ← pure (i2840 ^^^ i2842)
      let i2844 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2845 ← Zig.callR (math_rotr__anon_73568ece3220 i2844 (39 : BitVec 64))
      let i2846 ← pure (i2843 ^^^ i2845)
      let i2847 ← pure (Zig.addWrap i2838 i2846)
      let i2848 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2849 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i2850 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2851 ← pure (i2849 ||| i2850)
      let i2852 ← pure (i2848 &&& i2851)
      let i2853 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i2854 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2855 ← pure (i2853 &&& i2854)
      let i2856 ← pure (i2852 ||| i2855)
      let i2857 ← pure (Zig.addWrap i2847 i2856)
      let _i2858 ← Zig.store (α := BitVec 64) 8 i2837 i2857
      pure .br2808) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br2808 => (do
      match ← ((do
        let i2861 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i2862 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i2863 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2864 ← Zig.callR (math_rotr__anon_73568ece3220 i2863 (14 : BitVec 64))
        let i2865 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2866 ← Zig.callR (math_rotr__anon_73568ece3220 i2865 (18 : BitVec 64))
        let i2867 ← pure (i2864 ^^^ i2866)
        let i2868 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2869 ← Zig.callR (math_rotr__anon_73568ece3220 i2868 (41 : BitVec 64))
        let i2870 ← pure (i2867 ^^^ i2869)
        let i2871 ← pure (Zig.addWrap i2862 i2870)
        let i2872 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2873 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2874 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i2875 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2876 ← pure (i2874 ^^^ i2875)
        let i2877 ← pure (i2873 &&& i2876)
        let i2878 ← pure (i2872 ^^^ i2877)
        let i2879 ← pure (Zig.addWrap i2871 i2878)
        let i2880 ← pure (Zig.addWrap i2879 (4115178125766777443 : BitVec 64))
        let i2881 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (52 : BitVec 64)))
        let i2882 ← pure (Zig.addWrap i2880 i2881)
        let _i2883 ← Zig.store (α := BitVec 64) 8 i2861 i2882
        let i2884 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i2885 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i2886 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i2887 ← pure (Zig.addWrap i2885 i2886)
        let _i2888 ← Zig.store (α := BitVec 64) 8 i2884 i2887
        let i2889 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i2890 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i2891 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2892 ← Zig.callR (math_rotr__anon_73568ece3220 i2891 (28 : BitVec 64))
        let i2893 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2894 ← Zig.callR (math_rotr__anon_73568ece3220 i2893 (34 : BitVec 64))
        let i2895 ← pure (i2892 ^^^ i2894)
        let i2896 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2897 ← Zig.callR (math_rotr__anon_73568ece3220 i2896 (39 : BitVec 64))
        let i2898 ← pure (i2895 ^^^ i2897)
        let i2899 ← pure (Zig.addWrap i2890 i2898)
        let i2900 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2901 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i2902 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2903 ← pure (i2901 ||| i2902)
        let i2904 ← pure (i2900 &&& i2903)
        let i2905 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i2906 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2907 ← pure (i2905 &&& i2906)
        let i2908 ← pure (i2904 ||| i2907)
        let i2909 ← pure (Zig.addWrap i2899 i2908)
        let _i2910 ← Zig.store (α := BitVec 64) 8 i2889 i2909
        pure .br2860) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br2860 => (do
        match ← ((do
          let i2913 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i2914 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i2915 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2916 ← Zig.callR (math_rotr__anon_73568ece3220 i2915 (14 : BitVec 64))
          let i2917 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2918 ← Zig.callR (math_rotr__anon_73568ece3220 i2917 (18 : BitVec 64))
          let i2919 ← pure (i2916 ^^^ i2918)
          let i2920 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2921 ← Zig.callR (math_rotr__anon_73568ece3220 i2920 (41 : BitVec 64))
          let i2922 ← pure (i2919 ^^^ i2921)
          let i2923 ← pure (Zig.addWrap i2914 i2922)
          let i2924 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2925 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2926 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i2927 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2928 ← pure (i2926 ^^^ i2927)
          let i2929 ← pure (i2925 &&& i2928)
          let i2930 ← pure (i2924 ^^^ i2929)
          let i2931 ← pure (Zig.addWrap i2923 i2930)
          let i2932 ← pure (Zig.addWrap i2931 (5681478168544905931 : BitVec 64))
          let i2933 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (53 : BitVec 64)))
          let i2934 ← pure (Zig.addWrap i2932 i2933)
          let _i2935 ← Zig.store (α := BitVec 64) 8 i2913 i2934
          let i2936 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i2937 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i2938 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i2939 ← pure (Zig.addWrap i2937 i2938)
          let _i2940 ← Zig.store (α := BitVec 64) 8 i2936 i2939
          let i2941 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i2942 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i2943 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2944 ← Zig.callR (math_rotr__anon_73568ece3220 i2943 (28 : BitVec 64))
          let i2945 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2946 ← Zig.callR (math_rotr__anon_73568ece3220 i2945 (34 : BitVec 64))
          let i2947 ← pure (i2944 ^^^ i2946)
          let i2948 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2949 ← Zig.callR (math_rotr__anon_73568ece3220 i2948 (39 : BitVec 64))
          let i2950 ← pure (i2947 ^^^ i2949)
          let i2951 ← pure (Zig.addWrap i2942 i2950)
          let i2952 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2953 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i2954 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2955 ← pure (i2953 ||| i2954)
          let i2956 ← pure (i2952 &&& i2955)
          let i2957 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i2958 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2959 ← pure (i2957 &&& i2958)
          let i2960 ← pure (i2956 ||| i2959)
          let i2961 ← pure (Zig.addWrap i2951 i2960)
          let _i2962 ← Zig.store (α := BitVec 64) 8 i2941 i2961
          pure .br2912) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br2912 => (do
          match ← ((do
            let i2965 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i2966 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i2967 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2968 ← Zig.callR (math_rotr__anon_73568ece3220 i2967 (14 : BitVec 64))
            let i2969 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2970 ← Zig.callR (math_rotr__anon_73568ece3220 i2969 (18 : BitVec 64))
            let i2971 ← pure (i2968 ^^^ i2970)
            let i2972 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2973 ← Zig.callR (math_rotr__anon_73568ece3220 i2972 (41 : BitVec 64))
            let i2974 ← pure (i2971 ^^^ i2973)
            let i2975 ← pure (Zig.addWrap i2966 i2974)
            let i2976 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2977 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2978 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i2979 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2980 ← pure (i2978 ^^^ i2979)
            let i2981 ← pure (i2977 &&& i2980)
            let i2982 ← pure (i2976 ^^^ i2981)
            let i2983 ← pure (Zig.addWrap i2975 i2982)
            let i2984 ← pure (Zig.addWrap i2983 (6601373596472566643 : BitVec 64))
            let i2985 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (54 : BitVec 64)))
            let i2986 ← pure (Zig.addWrap i2984 i2985)
            let _i2987 ← Zig.store (α := BitVec 64) 8 i2965 i2986
            let i2988 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i2989 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i2990 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i2991 ← pure (Zig.addWrap i2989 i2990)
            let _i2992 ← Zig.store (α := BitVec 64) 8 i2988 i2991
            let i2993 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i2994 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i2995 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2996 ← Zig.callR (math_rotr__anon_73568ece3220 i2995 (28 : BitVec 64))
            let i2997 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2998 ← Zig.callR (math_rotr__anon_73568ece3220 i2997 (34 : BitVec 64))
            let i2999 ← pure (i2996 ^^^ i2998)
            let i3000 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3001 ← Zig.callR (math_rotr__anon_73568ece3220 i3000 (39 : BitVec 64))
            let i3002 ← pure (i2999 ^^^ i3001)
            let i3003 ← pure (Zig.addWrap i2994 i3002)
            let i3004 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i3005 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i3006 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3007 ← pure (i3005 ||| i3006)
            let i3008 ← pure (i3004 &&& i3007)
            let i3009 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i3010 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i3011 ← pure (i3009 &&& i3010)
            let i3012 ← pure (i3008 ||| i3011)
            let i3013 ← pure (Zig.addWrap i3003 i3012)
            let _i3014 ← Zig.store (α := BitVec 64) 8 i2993 i3013
            pure .br2964) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br2964 => (do
            match ← ((do
              let i3017 ← pure i152
              let i3018 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i3019 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3020 ← Zig.callR (math_rotr__anon_73568ece3220 i3019 (14 : BitVec 64))
              let i3021 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3022 ← Zig.callR (math_rotr__anon_73568ece3220 i3021 (18 : BitVec 64))
              let i3023 ← pure (i3020 ^^^ i3022)
              let i3024 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3025 ← Zig.callR (math_rotr__anon_73568ece3220 i3024 (41 : BitVec 64))
              let i3026 ← pure (i3023 ^^^ i3025)
              let i3027 ← pure (Zig.addWrap i3018 i3026)
              let i3028 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3029 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i3030 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i3031 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i3032 ← pure (i3030 ^^^ i3031)
              let i3033 ← pure (i3029 &&& i3032)
              let i3034 ← pure (i3028 ^^^ i3033)
              let i3035 ← pure (Zig.addWrap i3027 i3034)
              let i3036 ← pure (Zig.addWrap i3035 (7507060721942968483 : BitVec 64))
              let i3037 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (55 : BitVec 64)))
              let i3038 ← pure (Zig.addWrap i3036 i3037)
              let _i3039 ← Zig.store (α := BitVec 64) 8 i3017 i3038
              let i3040 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i3041 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i3042 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i3043 ← pure (Zig.addWrap i3041 i3042)
              let _i3044 ← Zig.store (α := BitVec 64) 8 i3040 i3043
              let i3045 ← pure i152
              let i3046 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i3047 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3048 ← Zig.callR (math_rotr__anon_73568ece3220 i3047 (28 : BitVec 64))
              let i3049 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3050 ← Zig.callR (math_rotr__anon_73568ece3220 i3049 (34 : BitVec 64))
              let i3051 ← pure (i3048 ^^^ i3050)
              let i3052 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3053 ← Zig.callR (math_rotr__anon_73568ece3220 i3052 (39 : BitVec 64))
              let i3054 ← pure (i3051 ^^^ i3053)
              let i3055 ← pure (Zig.addWrap i3046 i3054)
              let i3056 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i3057 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i3058 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3059 ← pure (i3057 ||| i3058)
              let i3060 ← pure (i3056 &&& i3059)
              let i3061 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i3062 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i3063 ← pure (i3061 &&& i3062)
              let i3064 ← pure (i3060 ||| i3063)
              let i3065 ← pure (Zig.addWrap i3055 i3064)
              let _i3066 ← Zig.store (α := BitVec 64) 8 i3045 i3065
              pure .br3016) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br3016 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3068 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2444 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i2445 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i2446 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i2447 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2448 ← Zig.callR (math_rotr__anon_73568ece3220 i2447 (14 : BitVec 64))
    let i2449 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2450 ← Zig.callR (math_rotr__anon_73568ece3220 i2449 (18 : BitVec 64))
    let i2451 ← pure (i2448 ^^^ i2450)
    let i2452 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2453 ← Zig.callR (math_rotr__anon_73568ece3220 i2452 (41 : BitVec 64))
    let i2454 ← pure (i2451 ^^^ i2453)
    let i2455 ← pure (Zig.addWrap i2446 i2454)
    let i2456 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2457 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2458 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i2459 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2460 ← pure (i2458 ^^^ i2459)
    let i2461 ← pure (i2457 &&& i2460)
    let i2462 ← pure (i2456 ^^^ i2461)
    let i2463 ← pure (Zig.addWrap i2455 i2462)
    let i2464 ← pure (Zig.addWrap i2463 (15101387698204529176 : BitVec 64))
    let i2465 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (44 : BitVec 64)))
    let i2466 ← pure (Zig.addWrap i2464 i2465)
    let _i2467 ← Zig.store (α := BitVec 64) 8 i2445 i2466
    let i2468 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i2469 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i2470 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i2471 ← pure (Zig.addWrap i2469 i2470)
    let _i2472 ← Zig.store (α := BitVec 64) 8 i2468 i2471
    let i2473 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i2474 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i2475 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2476 ← Zig.callR (math_rotr__anon_73568ece3220 i2475 (28 : BitVec 64))
    let i2477 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2478 ← Zig.callR (math_rotr__anon_73568ece3220 i2477 (34 : BitVec 64))
    let i2479 ← pure (i2476 ^^^ i2478)
    let i2480 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2481 ← Zig.callR (math_rotr__anon_73568ece3220 i2480 (39 : BitVec 64))
    let i2482 ← pure (i2479 ^^^ i2481)
    let i2483 ← pure (Zig.addWrap i2474 i2482)
    let i2484 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2485 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i2486 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2487 ← pure (i2485 ||| i2486)
    let i2488 ← pure (i2484 &&& i2487)
    let i2489 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i2490 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2491 ← pure (i2489 &&& i2490)
    let i2492 ← pure (i2488 ||| i2491)
    let i2493 ← pure (Zig.addWrap i2483 i2492)
    let _i2494 ← Zig.store (α := BitVec 64) 8 i2473 i2493
    pure .br2444) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br2444 => (do
    match ← ((do
      let i2497 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i2498 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i2499 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2500 ← Zig.callR (math_rotr__anon_73568ece3220 i2499 (14 : BitVec 64))
      let i2501 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2502 ← Zig.callR (math_rotr__anon_73568ece3220 i2501 (18 : BitVec 64))
      let i2503 ← pure (i2500 ^^^ i2502)
      let i2504 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2505 ← Zig.callR (math_rotr__anon_73568ece3220 i2504 (41 : BitVec 64))
      let i2506 ← pure (i2503 ^^^ i2505)
      let i2507 ← pure (Zig.addWrap i2498 i2506)
      let i2508 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2509 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2510 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i2511 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2512 ← pure (i2510 ^^^ i2511)
      let i2513 ← pure (i2509 &&& i2512)
      let i2514 ← pure (i2508 ^^^ i2513)
      let i2515 ← pure (Zig.addWrap i2507 i2514)
      let i2516 ← pure (Zig.addWrap i2515 (15463397548674623760 : BitVec 64))
      let i2517 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (45 : BitVec 64)))
      let i2518 ← pure (Zig.addWrap i2516 i2517)
      let _i2519 ← Zig.store (α := BitVec 64) 8 i2497 i2518
      let i2520 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i2521 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i2522 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i2523 ← pure (Zig.addWrap i2521 i2522)
      let _i2524 ← Zig.store (α := BitVec 64) 8 i2520 i2523
      let i2525 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i2526 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i2527 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2528 ← Zig.callR (math_rotr__anon_73568ece3220 i2527 (28 : BitVec 64))
      let i2529 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2530 ← Zig.callR (math_rotr__anon_73568ece3220 i2529 (34 : BitVec 64))
      let i2531 ← pure (i2528 ^^^ i2530)
      let i2532 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2533 ← Zig.callR (math_rotr__anon_73568ece3220 i2532 (39 : BitVec 64))
      let i2534 ← pure (i2531 ^^^ i2533)
      let i2535 ← pure (Zig.addWrap i2526 i2534)
      let i2536 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2537 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i2538 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2539 ← pure (i2537 ||| i2538)
      let i2540 ← pure (i2536 &&& i2539)
      let i2541 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i2542 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2543 ← pure (i2541 &&& i2542)
      let i2544 ← pure (i2540 ||| i2543)
      let i2545 ← pure (Zig.addWrap i2535 i2544)
      let _i2546 ← Zig.store (α := BitVec 64) 8 i2525 i2545
      pure .br2496) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br2496 => (do
      match ← ((do
        let i2549 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i2550 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i2551 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2552 ← Zig.callR (math_rotr__anon_73568ece3220 i2551 (14 : BitVec 64))
        let i2553 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2554 ← Zig.callR (math_rotr__anon_73568ece3220 i2553 (18 : BitVec 64))
        let i2555 ← pure (i2552 ^^^ i2554)
        let i2556 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2557 ← Zig.callR (math_rotr__anon_73568ece3220 i2556 (41 : BitVec 64))
        let i2558 ← pure (i2555 ^^^ i2557)
        let i2559 ← pure (Zig.addWrap i2550 i2558)
        let i2560 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2561 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2562 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i2563 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2564 ← pure (i2562 ^^^ i2563)
        let i2565 ← pure (i2561 &&& i2564)
        let i2566 ← pure (i2560 ^^^ i2565)
        let i2567 ← pure (Zig.addWrap i2559 i2566)
        let i2568 ← pure (Zig.addWrap i2567 (17586052441742319658 : BitVec 64))
        let i2569 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (46 : BitVec 64)))
        let i2570 ← pure (Zig.addWrap i2568 i2569)
        let _i2571 ← Zig.store (α := BitVec 64) 8 i2549 i2570
        let i2572 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i2573 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i2574 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i2575 ← pure (Zig.addWrap i2573 i2574)
        let _i2576 ← Zig.store (α := BitVec 64) 8 i2572 i2575
        let i2577 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i2578 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i2579 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2580 ← Zig.callR (math_rotr__anon_73568ece3220 i2579 (28 : BitVec 64))
        let i2581 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2582 ← Zig.callR (math_rotr__anon_73568ece3220 i2581 (34 : BitVec 64))
        let i2583 ← pure (i2580 ^^^ i2582)
        let i2584 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2585 ← Zig.callR (math_rotr__anon_73568ece3220 i2584 (39 : BitVec 64))
        let i2586 ← pure (i2583 ^^^ i2585)
        let i2587 ← pure (Zig.addWrap i2578 i2586)
        let i2588 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2589 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i2590 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2591 ← pure (i2589 ||| i2590)
        let i2592 ← pure (i2588 &&& i2591)
        let i2593 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i2594 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2595 ← pure (i2593 &&& i2594)
        let i2596 ← pure (i2592 ||| i2595)
        let i2597 ← pure (Zig.addWrap i2587 i2596)
        let _i2598 ← Zig.store (α := BitVec 64) 8 i2577 i2597
        pure .br2548) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br2548 => (do
        match ← ((do
          let i2601 ← pure i152
          let i2602 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i2603 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2604 ← Zig.callR (math_rotr__anon_73568ece3220 i2603 (14 : BitVec 64))
          let i2605 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2606 ← Zig.callR (math_rotr__anon_73568ece3220 i2605 (18 : BitVec 64))
          let i2607 ← pure (i2604 ^^^ i2606)
          let i2608 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2609 ← Zig.callR (math_rotr__anon_73568ece3220 i2608 (41 : BitVec 64))
          let i2610 ← pure (i2607 ^^^ i2609)
          let i2611 ← pure (Zig.addWrap i2602 i2610)
          let i2612 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2613 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2614 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i2615 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2616 ← pure (i2614 ^^^ i2615)
          let i2617 ← pure (i2613 &&& i2616)
          let i2618 ← pure (i2612 ^^^ i2617)
          let i2619 ← pure (Zig.addWrap i2611 i2618)
          let i2620 ← pure (Zig.addWrap i2619 (1182934255886127544 : BitVec 64))
          let i2621 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (47 : BitVec 64)))
          let i2622 ← pure (Zig.addWrap i2620 i2621)
          let _i2623 ← Zig.store (α := BitVec 64) 8 i2601 i2622
          let i2624 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i2625 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i2626 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i2627 ← pure (Zig.addWrap i2625 i2626)
          let _i2628 ← Zig.store (α := BitVec 64) 8 i2624 i2627
          let i2629 ← pure i152
          let i2630 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i2631 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2632 ← Zig.callR (math_rotr__anon_73568ece3220 i2631 (28 : BitVec 64))
          let i2633 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2634 ← Zig.callR (math_rotr__anon_73568ece3220 i2633 (34 : BitVec 64))
          let i2635 ← pure (i2632 ^^^ i2634)
          let i2636 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2637 ← Zig.callR (math_rotr__anon_73568ece3220 i2636 (39 : BitVec 64))
          let i2638 ← pure (i2635 ^^^ i2637)
          let i2639 ← pure (Zig.addWrap i2630 i2638)
          let i2640 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2641 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i2642 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2643 ← pure (i2641 ||| i2642)
          let i2644 ← pure (i2640 &&& i2643)
          let i2645 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i2646 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2647 ← pure (i2645 &&& i2646)
          let i2648 ← pure (i2644 ||| i2647)
          let i2649 ← pure (Zig.addWrap i2639 i2648)
          let _i2650 ← Zig.store (α := BitVec 64) 8 i2629 i2649
          pure .br2600) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br2600 => (do
          match ← ((do
            let i2653 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i2654 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i2655 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2656 ← Zig.callR (math_rotr__anon_73568ece3220 i2655 (14 : BitVec 64))
            let i2657 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2658 ← Zig.callR (math_rotr__anon_73568ece3220 i2657 (18 : BitVec 64))
            let i2659 ← pure (i2656 ^^^ i2658)
            let i2660 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2661 ← Zig.callR (math_rotr__anon_73568ece3220 i2660 (41 : BitVec 64))
            let i2662 ← pure (i2659 ^^^ i2661)
            let i2663 ← pure (Zig.addWrap i2654 i2662)
            let i2664 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2665 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2666 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i2667 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2668 ← pure (i2666 ^^^ i2667)
            let i2669 ← pure (i2665 &&& i2668)
            let i2670 ← pure (i2664 ^^^ i2669)
            let i2671 ← pure (Zig.addWrap i2663 i2670)
            let i2672 ← pure (Zig.addWrap i2671 (1847814050463011016 : BitVec 64))
            let i2673 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (48 : BitVec 64)))
            let i2674 ← pure (Zig.addWrap i2672 i2673)
            let _i2675 ← Zig.store (α := BitVec 64) 8 i2653 i2674
            let i2676 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i2677 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i2678 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i2679 ← pure (Zig.addWrap i2677 i2678)
            let _i2680 ← Zig.store (α := BitVec 64) 8 i2676 i2679
            let i2681 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i2682 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i2683 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2684 ← Zig.callR (math_rotr__anon_73568ece3220 i2683 (28 : BitVec 64))
            let i2685 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2686 ← Zig.callR (math_rotr__anon_73568ece3220 i2685 (34 : BitVec 64))
            let i2687 ← pure (i2684 ^^^ i2686)
            let i2688 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2689 ← Zig.callR (math_rotr__anon_73568ece3220 i2688 (39 : BitVec 64))
            let i2690 ← pure (i2687 ^^^ i2689)
            let i2691 ← pure (Zig.addWrap i2682 i2690)
            let i2692 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2693 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i2694 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2695 ← pure (i2693 ||| i2694)
            let i2696 ← pure (i2692 &&& i2695)
            let i2697 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i2698 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2699 ← pure (i2697 &&& i2698)
            let i2700 ← pure (i2696 ||| i2699)
            let i2701 ← pure (Zig.addWrap i2691 i2700)
            let _i2702 ← Zig.store (α := BitVec 64) 8 i2681 i2701
            pure .br2652) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br2652 => (do
            match ← ((do
              let i2705 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i2706 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i2707 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2708 ← Zig.callR (math_rotr__anon_73568ece3220 i2707 (14 : BitVec 64))
              let i2709 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2710 ← Zig.callR (math_rotr__anon_73568ece3220 i2709 (18 : BitVec 64))
              let i2711 ← pure (i2708 ^^^ i2710)
              let i2712 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2713 ← Zig.callR (math_rotr__anon_73568ece3220 i2712 (41 : BitVec 64))
              let i2714 ← pure (i2711 ^^^ i2713)
              let i2715 ← pure (Zig.addWrap i2706 i2714)
              let i2716 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2717 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2718 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i2719 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2720 ← pure (i2718 ^^^ i2719)
              let i2721 ← pure (i2717 &&& i2720)
              let i2722 ← pure (i2716 ^^^ i2721)
              let i2723 ← pure (Zig.addWrap i2715 i2722)
              let i2724 ← pure (Zig.addWrap i2723 (2177327727835720531 : BitVec 64))
              let i2725 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (49 : BitVec 64)))
              let i2726 ← pure (Zig.addWrap i2724 i2725)
              let _i2727 ← Zig.store (α := BitVec 64) 8 i2705 i2726
              let i2728 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i2729 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i2730 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i2731 ← pure (Zig.addWrap i2729 i2730)
              let _i2732 ← Zig.store (α := BitVec 64) 8 i2728 i2731
              let i2733 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i2734 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i2735 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2736 ← Zig.callR (math_rotr__anon_73568ece3220 i2735 (28 : BitVec 64))
              let i2737 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2738 ← Zig.callR (math_rotr__anon_73568ece3220 i2737 (34 : BitVec 64))
              let i2739 ← pure (i2736 ^^^ i2738)
              let i2740 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2741 ← Zig.callR (math_rotr__anon_73568ece3220 i2740 (39 : BitVec 64))
              let i2742 ← pure (i2739 ^^^ i2741)
              let i2743 ← pure (Zig.addWrap i2734 i2742)
              let i2744 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2745 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i2746 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2747 ← pure (i2745 ||| i2746)
              let i2748 ← pure (i2744 &&& i2747)
              let i2749 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i2750 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2751 ← pure (i2749 &&& i2750)
              let i2752 ← pure (i2748 ||| i2751)
              let i2753 ← pure (Zig.addWrap i2743 i2752)
              let _i2754 ← Zig.store (α := BitVec 64) 8 i2733 i2753
              pure .br2704) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br2704 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2756 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2132 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i2133 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i2134 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i2135 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2136 ← Zig.callR (math_rotr__anon_73568ece3220 i2135 (14 : BitVec 64))
    let i2137 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2138 ← Zig.callR (math_rotr__anon_73568ece3220 i2137 (18 : BitVec 64))
    let i2139 ← pure (i2136 ^^^ i2138)
    let i2140 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2141 ← Zig.callR (math_rotr__anon_73568ece3220 i2140 (41 : BitVec 64))
    let i2142 ← pure (i2139 ^^^ i2141)
    let i2143 ← pure (Zig.addWrap i2134 i2142)
    let i2144 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2145 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i2146 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i2147 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i2148 ← pure (i2146 ^^^ i2147)
    let i2149 ← pure (i2145 &&& i2148)
    let i2150 ← pure (i2144 ^^^ i2149)
    let i2151 ← pure (Zig.addWrap i2143 i2150)
    let i2152 ← pure (Zig.addWrap i2151 (9350256976987008742 : BitVec 64))
    let i2153 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (38 : BitVec 64)))
    let i2154 ← pure (Zig.addWrap i2152 i2153)
    let _i2155 ← Zig.store (α := BitVec 64) 8 i2133 i2154
    let i2156 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i2157 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i2158 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i2159 ← pure (Zig.addWrap i2157 i2158)
    let _i2160 ← Zig.store (α := BitVec 64) 8 i2156 i2159
    let i2161 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i2162 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i2163 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2164 ← Zig.callR (math_rotr__anon_73568ece3220 i2163 (28 : BitVec 64))
    let i2165 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2166 ← Zig.callR (math_rotr__anon_73568ece3220 i2165 (34 : BitVec 64))
    let i2167 ← pure (i2164 ^^^ i2166)
    let i2168 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2169 ← Zig.callR (math_rotr__anon_73568ece3220 i2168 (39 : BitVec 64))
    let i2170 ← pure (i2167 ^^^ i2169)
    let i2171 ← pure (Zig.addWrap i2162 i2170)
    let i2172 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i2173 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i2174 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2175 ← pure (i2173 ||| i2174)
    let i2176 ← pure (i2172 &&& i2175)
    let i2177 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i2178 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i2179 ← pure (i2177 &&& i2178)
    let i2180 ← pure (i2176 ||| i2179)
    let i2181 ← pure (Zig.addWrap i2171 i2180)
    let _i2182 ← Zig.store (α := BitVec 64) 8 i2161 i2181
    pure .br2132) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br2132 => (do
    match ← ((do
      let i2185 ← pure i152
      let i2186 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i2187 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2188 ← Zig.callR (math_rotr__anon_73568ece3220 i2187 (14 : BitVec 64))
      let i2189 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2190 ← Zig.callR (math_rotr__anon_73568ece3220 i2189 (18 : BitVec 64))
      let i2191 ← pure (i2188 ^^^ i2190)
      let i2192 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2193 ← Zig.callR (math_rotr__anon_73568ece3220 i2192 (41 : BitVec 64))
      let i2194 ← pure (i2191 ^^^ i2193)
      let i2195 ← pure (Zig.addWrap i2186 i2194)
      let i2196 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2197 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i2198 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i2199 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i2200 ← pure (i2198 ^^^ i2199)
      let i2201 ← pure (i2197 &&& i2200)
      let i2202 ← pure (i2196 ^^^ i2201)
      let i2203 ← pure (Zig.addWrap i2195 i2202)
      let i2204 ← pure (Zig.addWrap i2203 (10552545826968843579 : BitVec 64))
      let i2205 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (39 : BitVec 64)))
      let i2206 ← pure (Zig.addWrap i2204 i2205)
      let _i2207 ← Zig.store (α := BitVec 64) 8 i2185 i2206
      let i2208 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i2209 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i2210 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i2211 ← pure (Zig.addWrap i2209 i2210)
      let _i2212 ← Zig.store (α := BitVec 64) 8 i2208 i2211
      let i2213 ← pure i152
      let i2214 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i2215 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2216 ← Zig.callR (math_rotr__anon_73568ece3220 i2215 (28 : BitVec 64))
      let i2217 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2218 ← Zig.callR (math_rotr__anon_73568ece3220 i2217 (34 : BitVec 64))
      let i2219 ← pure (i2216 ^^^ i2218)
      let i2220 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2221 ← Zig.callR (math_rotr__anon_73568ece3220 i2220 (39 : BitVec 64))
      let i2222 ← pure (i2219 ^^^ i2221)
      let i2223 ← pure (Zig.addWrap i2214 i2222)
      let i2224 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i2225 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i2226 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2227 ← pure (i2225 ||| i2226)
      let i2228 ← pure (i2224 &&& i2227)
      let i2229 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i2230 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i2231 ← pure (i2229 &&& i2230)
      let i2232 ← pure (i2228 ||| i2231)
      let i2233 ← pure (Zig.addWrap i2223 i2232)
      let _i2234 ← Zig.store (α := BitVec 64) 8 i2213 i2233
      pure .br2184) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br2184 => (do
      match ← ((do
        let i2237 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i2238 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i2239 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2240 ← Zig.callR (math_rotr__anon_73568ece3220 i2239 (14 : BitVec 64))
        let i2241 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2242 ← Zig.callR (math_rotr__anon_73568ece3220 i2241 (18 : BitVec 64))
        let i2243 ← pure (i2240 ^^^ i2242)
        let i2244 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2245 ← Zig.callR (math_rotr__anon_73568ece3220 i2244 (41 : BitVec 64))
        let i2246 ← pure (i2243 ^^^ i2245)
        let i2247 ← pure (Zig.addWrap i2238 i2246)
        let i2248 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2249 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i2250 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i2251 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i2252 ← pure (i2250 ^^^ i2251)
        let i2253 ← pure (i2249 &&& i2252)
        let i2254 ← pure (i2248 ^^^ i2253)
        let i2255 ← pure (Zig.addWrap i2247 i2254)
        let i2256 ← pure (Zig.addWrap i2255 (11727347734174303076 : BitVec 64))
        let i2257 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (40 : BitVec 64)))
        let i2258 ← pure (Zig.addWrap i2256 i2257)
        let _i2259 ← Zig.store (α := BitVec 64) 8 i2237 i2258
        let i2260 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i2261 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i2262 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i2263 ← pure (Zig.addWrap i2261 i2262)
        let _i2264 ← Zig.store (α := BitVec 64) 8 i2260 i2263
        let i2265 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i2266 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i2267 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2268 ← Zig.callR (math_rotr__anon_73568ece3220 i2267 (28 : BitVec 64))
        let i2269 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2270 ← Zig.callR (math_rotr__anon_73568ece3220 i2269 (34 : BitVec 64))
        let i2271 ← pure (i2268 ^^^ i2270)
        let i2272 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2273 ← Zig.callR (math_rotr__anon_73568ece3220 i2272 (39 : BitVec 64))
        let i2274 ← pure (i2271 ^^^ i2273)
        let i2275 ← pure (Zig.addWrap i2266 i2274)
        let i2276 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i2277 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i2278 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2279 ← pure (i2277 ||| i2278)
        let i2280 ← pure (i2276 &&& i2279)
        let i2281 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i2282 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i2283 ← pure (i2281 &&& i2282)
        let i2284 ← pure (i2280 ||| i2283)
        let i2285 ← pure (Zig.addWrap i2275 i2284)
        let _i2286 ← Zig.store (α := BitVec 64) 8 i2265 i2285
        pure .br2236) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br2236 => (do
        match ← ((do
          let i2289 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i2290 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i2291 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2292 ← Zig.callR (math_rotr__anon_73568ece3220 i2291 (14 : BitVec 64))
          let i2293 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2294 ← Zig.callR (math_rotr__anon_73568ece3220 i2293 (18 : BitVec 64))
          let i2295 ← pure (i2292 ^^^ i2294)
          let i2296 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2297 ← Zig.callR (math_rotr__anon_73568ece3220 i2296 (41 : BitVec 64))
          let i2298 ← pure (i2295 ^^^ i2297)
          let i2299 ← pure (Zig.addWrap i2290 i2298)
          let i2300 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2301 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i2302 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i2303 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2304 ← pure (i2302 ^^^ i2303)
          let i2305 ← pure (i2301 &&& i2304)
          let i2306 ← pure (i2300 ^^^ i2305)
          let i2307 ← pure (Zig.addWrap i2299 i2306)
          let i2308 ← pure (Zig.addWrap i2307 (12113106623233404929 : BitVec 64))
          let i2309 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (41 : BitVec 64)))
          let i2310 ← pure (Zig.addWrap i2308 i2309)
          let _i2311 ← Zig.store (α := BitVec 64) 8 i2289 i2310
          let i2312 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i2313 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i2314 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i2315 ← pure (Zig.addWrap i2313 i2314)
          let _i2316 ← Zig.store (α := BitVec 64) 8 i2312 i2315
          let i2317 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i2318 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i2319 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2320 ← Zig.callR (math_rotr__anon_73568ece3220 i2319 (28 : BitVec 64))
          let i2321 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2322 ← Zig.callR (math_rotr__anon_73568ece3220 i2321 (34 : BitVec 64))
          let i2323 ← pure (i2320 ^^^ i2322)
          let i2324 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2325 ← Zig.callR (math_rotr__anon_73568ece3220 i2324 (39 : BitVec 64))
          let i2326 ← pure (i2323 ^^^ i2325)
          let i2327 ← pure (Zig.addWrap i2318 i2326)
          let i2328 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2329 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i2330 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2331 ← pure (i2329 ||| i2330)
          let i2332 ← pure (i2328 &&& i2331)
          let i2333 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i2334 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i2335 ← pure (i2333 &&& i2334)
          let i2336 ← pure (i2332 ||| i2335)
          let i2337 ← pure (Zig.addWrap i2327 i2336)
          let _i2338 ← Zig.store (α := BitVec 64) 8 i2317 i2337
          pure .br2288) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br2288 => (do
          match ← ((do
            let i2341 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i2342 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i2343 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2344 ← Zig.callR (math_rotr__anon_73568ece3220 i2343 (14 : BitVec 64))
            let i2345 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2346 ← Zig.callR (math_rotr__anon_73568ece3220 i2345 (18 : BitVec 64))
            let i2347 ← pure (i2344 ^^^ i2346)
            let i2348 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2349 ← Zig.callR (math_rotr__anon_73568ece3220 i2348 (41 : BitVec 64))
            let i2350 ← pure (i2347 ^^^ i2349)
            let i2351 ← pure (Zig.addWrap i2342 i2350)
            let i2352 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2353 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2354 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i2355 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2356 ← pure (i2354 ^^^ i2355)
            let i2357 ← pure (i2353 &&& i2356)
            let i2358 ← pure (i2352 ^^^ i2357)
            let i2359 ← pure (Zig.addWrap i2351 i2358)
            let i2360 ← pure (Zig.addWrap i2359 (14000437183269869457 : BitVec 64))
            let i2361 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (42 : BitVec 64)))
            let i2362 ← pure (Zig.addWrap i2360 i2361)
            let _i2363 ← Zig.store (α := BitVec 64) 8 i2341 i2362
            let i2364 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i2365 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i2366 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i2367 ← pure (Zig.addWrap i2365 i2366)
            let _i2368 ← Zig.store (α := BitVec 64) 8 i2364 i2367
            let i2369 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i2370 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i2371 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2372 ← Zig.callR (math_rotr__anon_73568ece3220 i2371 (28 : BitVec 64))
            let i2373 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2374 ← Zig.callR (math_rotr__anon_73568ece3220 i2373 (34 : BitVec 64))
            let i2375 ← pure (i2372 ^^^ i2374)
            let i2376 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2377 ← Zig.callR (math_rotr__anon_73568ece3220 i2376 (39 : BitVec 64))
            let i2378 ← pure (i2375 ^^^ i2377)
            let i2379 ← pure (Zig.addWrap i2370 i2378)
            let i2380 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2381 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i2382 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2383 ← pure (i2381 ||| i2382)
            let i2384 ← pure (i2380 &&& i2383)
            let i2385 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i2386 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2387 ← pure (i2385 &&& i2386)
            let i2388 ← pure (i2384 ||| i2387)
            let i2389 ← pure (Zig.addWrap i2379 i2388)
            let _i2390 ← Zig.store (α := BitVec 64) 8 i2369 i2389
            pure .br2340) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br2340 => (do
            match ← ((do
              let i2393 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i2394 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i2395 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2396 ← Zig.callR (math_rotr__anon_73568ece3220 i2395 (14 : BitVec 64))
              let i2397 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2398 ← Zig.callR (math_rotr__anon_73568ece3220 i2397 (18 : BitVec 64))
              let i2399 ← pure (i2396 ^^^ i2398)
              let i2400 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2401 ← Zig.callR (math_rotr__anon_73568ece3220 i2400 (41 : BitVec 64))
              let i2402 ← pure (i2399 ^^^ i2401)
              let i2403 ← pure (Zig.addWrap i2394 i2402)
              let i2404 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2405 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2406 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i2407 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2408 ← pure (i2406 ^^^ i2407)
              let i2409 ← pure (i2405 &&& i2408)
              let i2410 ← pure (i2404 ^^^ i2409)
              let i2411 ← pure (Zig.addWrap i2403 i2410)
              let i2412 ← pure (Zig.addWrap i2411 (14369950271660146224 : BitVec 64))
              let i2413 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (43 : BitVec 64)))
              let i2414 ← pure (Zig.addWrap i2412 i2413)
              let _i2415 ← Zig.store (α := BitVec 64) 8 i2393 i2414
              let i2416 ← pure i152
              let i2417 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i2418 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i2419 ← pure (Zig.addWrap i2417 i2418)
              let _i2420 ← Zig.store (α := BitVec 64) 8 i2416 i2419
              let i2421 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i2422 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i2423 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2424 ← Zig.callR (math_rotr__anon_73568ece3220 i2423 (28 : BitVec 64))
              let i2425 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2426 ← Zig.callR (math_rotr__anon_73568ece3220 i2425 (34 : BitVec 64))
              let i2427 ← pure (i2424 ^^^ i2426)
              let i2428 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2429 ← Zig.callR (math_rotr__anon_73568ece3220 i2428 (39 : BitVec 64))
              let i2430 ← pure (i2427 ^^^ i2429)
              let i2431 ← pure (Zig.addWrap i2422 i2430)
              let i2432 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2433 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i2434 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2435 ← pure (i2433 ||| i2434)
              let i2436 ← pure (i2432 &&& i2435)
              let i2437 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i2438 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2439 ← pure (i2437 &&& i2438)
              let i2440 ← pure (i2436 ||| i2439)
              let i2441 ← pure (Zig.addWrap i2431 i2440)
              let _i2442 ← Zig.store (α := BitVec 64) 8 i2421 i2441
              pure .br2392) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br2392 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2444 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1820 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i1821 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i1822 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i1823 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1824 ← Zig.callR (math_rotr__anon_73568ece3220 i1823 (14 : BitVec 64))
    let i1825 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1826 ← Zig.callR (math_rotr__anon_73568ece3220 i1825 (18 : BitVec 64))
    let i1827 ← pure (i1824 ^^^ i1826)
    let i1828 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1829 ← Zig.callR (math_rotr__anon_73568ece3220 i1828 (41 : BitVec 64))
    let i1830 ← pure (i1827 ^^^ i1829)
    let i1831 ← pure (Zig.addWrap i1822 i1830)
    let i1832 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1833 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1834 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i1835 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1836 ← pure (i1834 ^^^ i1835)
    let i1837 ← pure (i1833 &&& i1836)
    let i1838 ← pure (i1832 ^^^ i1837)
    let i1839 ← pure (Zig.addWrap i1831 i1838)
    let i1840 ← pure (Zig.addWrap i1839 (2861767655752347644 : BitVec 64))
    let i1841 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (32 : BitVec 64)))
    let i1842 ← pure (Zig.addWrap i1840 i1841)
    let _i1843 ← Zig.store (α := BitVec 64) 8 i1821 i1842
    let i1844 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i1845 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i1846 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i1847 ← pure (Zig.addWrap i1845 i1846)
    let _i1848 ← Zig.store (α := BitVec 64) 8 i1844 i1847
    let i1849 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i1850 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i1851 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1852 ← Zig.callR (math_rotr__anon_73568ece3220 i1851 (28 : BitVec 64))
    let i1853 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1854 ← Zig.callR (math_rotr__anon_73568ece3220 i1853 (34 : BitVec 64))
    let i1855 ← pure (i1852 ^^^ i1854)
    let i1856 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1857 ← Zig.callR (math_rotr__anon_73568ece3220 i1856 (39 : BitVec 64))
    let i1858 ← pure (i1855 ^^^ i1857)
    let i1859 ← pure (Zig.addWrap i1850 i1858)
    let i1860 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1861 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i1862 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1863 ← pure (i1861 ||| i1862)
    let i1864 ← pure (i1860 &&& i1863)
    let i1865 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i1866 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1867 ← pure (i1865 &&& i1866)
    let i1868 ← pure (i1864 ||| i1867)
    let i1869 ← pure (Zig.addWrap i1859 i1868)
    let _i1870 ← Zig.store (α := BitVec 64) 8 i1849 i1869
    pure .br1820) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br1820 => (do
    match ← ((do
      let i1873 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i1874 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i1875 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1876 ← Zig.callR (math_rotr__anon_73568ece3220 i1875 (14 : BitVec 64))
      let i1877 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1878 ← Zig.callR (math_rotr__anon_73568ece3220 i1877 (18 : BitVec 64))
      let i1879 ← pure (i1876 ^^^ i1878)
      let i1880 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1881 ← Zig.callR (math_rotr__anon_73568ece3220 i1880 (41 : BitVec 64))
      let i1882 ← pure (i1879 ^^^ i1881)
      let i1883 ← pure (Zig.addWrap i1874 i1882)
      let i1884 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1885 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1886 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i1887 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1888 ← pure (i1886 ^^^ i1887)
      let i1889 ← pure (i1885 &&& i1888)
      let i1890 ← pure (i1884 ^^^ i1889)
      let i1891 ← pure (Zig.addWrap i1883 i1890)
      let i1892 ← pure (Zig.addWrap i1891 (3322285676063803686 : BitVec 64))
      let i1893 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (33 : BitVec 64)))
      let i1894 ← pure (Zig.addWrap i1892 i1893)
      let _i1895 ← Zig.store (α := BitVec 64) 8 i1873 i1894
      let i1896 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i1897 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i1898 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i1899 ← pure (Zig.addWrap i1897 i1898)
      let _i1900 ← Zig.store (α := BitVec 64) 8 i1896 i1899
      let i1901 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i1902 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i1903 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1904 ← Zig.callR (math_rotr__anon_73568ece3220 i1903 (28 : BitVec 64))
      let i1905 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1906 ← Zig.callR (math_rotr__anon_73568ece3220 i1905 (34 : BitVec 64))
      let i1907 ← pure (i1904 ^^^ i1906)
      let i1908 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1909 ← Zig.callR (math_rotr__anon_73568ece3220 i1908 (39 : BitVec 64))
      let i1910 ← pure (i1907 ^^^ i1909)
      let i1911 ← pure (Zig.addWrap i1902 i1910)
      let i1912 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1913 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i1914 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1915 ← pure (i1913 ||| i1914)
      let i1916 ← pure (i1912 &&& i1915)
      let i1917 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i1918 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1919 ← pure (i1917 &&& i1918)
      let i1920 ← pure (i1916 ||| i1919)
      let i1921 ← pure (Zig.addWrap i1911 i1920)
      let _i1922 ← Zig.store (α := BitVec 64) 8 i1901 i1921
      pure .br1872) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br1872 => (do
      match ← ((do
        let i1925 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i1926 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i1927 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1928 ← Zig.callR (math_rotr__anon_73568ece3220 i1927 (14 : BitVec 64))
        let i1929 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1930 ← Zig.callR (math_rotr__anon_73568ece3220 i1929 (18 : BitVec 64))
        let i1931 ← pure (i1928 ^^^ i1930)
        let i1932 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1933 ← Zig.callR (math_rotr__anon_73568ece3220 i1932 (41 : BitVec 64))
        let i1934 ← pure (i1931 ^^^ i1933)
        let i1935 ← pure (Zig.addWrap i1926 i1934)
        let i1936 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1937 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1938 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i1939 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1940 ← pure (i1938 ^^^ i1939)
        let i1941 ← pure (i1937 &&& i1940)
        let i1942 ← pure (i1936 ^^^ i1941)
        let i1943 ← pure (Zig.addWrap i1935 i1942)
        let i1944 ← pure (Zig.addWrap i1943 (5560940570517711597 : BitVec 64))
        let i1945 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (34 : BitVec 64)))
        let i1946 ← pure (Zig.addWrap i1944 i1945)
        let _i1947 ← Zig.store (α := BitVec 64) 8 i1925 i1946
        let i1948 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i1949 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i1950 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i1951 ← pure (Zig.addWrap i1949 i1950)
        let _i1952 ← Zig.store (α := BitVec 64) 8 i1948 i1951
        let i1953 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i1954 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i1955 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1956 ← Zig.callR (math_rotr__anon_73568ece3220 i1955 (28 : BitVec 64))
        let i1957 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1958 ← Zig.callR (math_rotr__anon_73568ece3220 i1957 (34 : BitVec 64))
        let i1959 ← pure (i1956 ^^^ i1958)
        let i1960 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1961 ← Zig.callR (math_rotr__anon_73568ece3220 i1960 (39 : BitVec 64))
        let i1962 ← pure (i1959 ^^^ i1961)
        let i1963 ← pure (Zig.addWrap i1954 i1962)
        let i1964 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1965 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i1966 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1967 ← pure (i1965 ||| i1966)
        let i1968 ← pure (i1964 &&& i1967)
        let i1969 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i1970 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1971 ← pure (i1969 &&& i1970)
        let i1972 ← pure (i1968 ||| i1971)
        let i1973 ← pure (Zig.addWrap i1963 i1972)
        let _i1974 ← Zig.store (α := BitVec 64) 8 i1953 i1973
        pure .br1924) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br1924 => (do
        match ← ((do
          let i1977 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i1978 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i1979 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1980 ← Zig.callR (math_rotr__anon_73568ece3220 i1979 (14 : BitVec 64))
          let i1981 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1982 ← Zig.callR (math_rotr__anon_73568ece3220 i1981 (18 : BitVec 64))
          let i1983 ← pure (i1980 ^^^ i1982)
          let i1984 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1985 ← Zig.callR (math_rotr__anon_73568ece3220 i1984 (41 : BitVec 64))
          let i1986 ← pure (i1983 ^^^ i1985)
          let i1987 ← pure (Zig.addWrap i1978 i1986)
          let i1988 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1989 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1990 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i1991 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1992 ← pure (i1990 ^^^ i1991)
          let i1993 ← pure (i1989 &&& i1992)
          let i1994 ← pure (i1988 ^^^ i1993)
          let i1995 ← pure (Zig.addWrap i1987 i1994)
          let i1996 ← pure (Zig.addWrap i1995 (5996557281743188959 : BitVec 64))
          let i1997 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (35 : BitVec 64)))
          let i1998 ← pure (Zig.addWrap i1996 i1997)
          let _i1999 ← Zig.store (α := BitVec 64) 8 i1977 i1998
          let i2000 ← pure i152
          let i2001 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i2002 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i2003 ← pure (Zig.addWrap i2001 i2002)
          let _i2004 ← Zig.store (α := BitVec 64) 8 i2000 i2003
          let i2005 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i2006 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i2007 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2008 ← Zig.callR (math_rotr__anon_73568ece3220 i2007 (28 : BitVec 64))
          let i2009 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2010 ← Zig.callR (math_rotr__anon_73568ece3220 i2009 (34 : BitVec 64))
          let i2011 ← pure (i2008 ^^^ i2010)
          let i2012 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2013 ← Zig.callR (math_rotr__anon_73568ece3220 i2012 (39 : BitVec 64))
          let i2014 ← pure (i2011 ^^^ i2013)
          let i2015 ← pure (Zig.addWrap i2006 i2014)
          let i2016 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i2017 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i2018 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2019 ← pure (i2017 ||| i2018)
          let i2020 ← pure (i2016 &&& i2019)
          let i2021 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i2022 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i2023 ← pure (i2021 &&& i2022)
          let i2024 ← pure (i2020 ||| i2023)
          let i2025 ← pure (Zig.addWrap i2015 i2024)
          let _i2026 ← Zig.store (α := BitVec 64) 8 i2005 i2025
          pure .br1976) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br1976 => (do
          match ← ((do
            let i2029 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i2030 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i2031 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2032 ← Zig.callR (math_rotr__anon_73568ece3220 i2031 (14 : BitVec 64))
            let i2033 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2034 ← Zig.callR (math_rotr__anon_73568ece3220 i2033 (18 : BitVec 64))
            let i2035 ← pure (i2032 ^^^ i2034)
            let i2036 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2037 ← Zig.callR (math_rotr__anon_73568ece3220 i2036 (41 : BitVec 64))
            let i2038 ← pure (i2035 ^^^ i2037)
            let i2039 ← pure (Zig.addWrap i2030 i2038)
            let i2040 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2041 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i2042 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i2043 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i2044 ← pure (i2042 ^^^ i2043)
            let i2045 ← pure (i2041 &&& i2044)
            let i2046 ← pure (i2040 ^^^ i2045)
            let i2047 ← pure (Zig.addWrap i2039 i2046)
            let i2048 ← pure (Zig.addWrap i2047 (7280758554555802590 : BitVec 64))
            let i2049 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (36 : BitVec 64)))
            let i2050 ← pure (Zig.addWrap i2048 i2049)
            let _i2051 ← Zig.store (α := BitVec 64) 8 i2029 i2050
            let i2052 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i2053 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i2054 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i2055 ← pure (Zig.addWrap i2053 i2054)
            let _i2056 ← Zig.store (α := BitVec 64) 8 i2052 i2055
            let i2057 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i2058 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i2059 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2060 ← Zig.callR (math_rotr__anon_73568ece3220 i2059 (28 : BitVec 64))
            let i2061 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2062 ← Zig.callR (math_rotr__anon_73568ece3220 i2061 (34 : BitVec 64))
            let i2063 ← pure (i2060 ^^^ i2062)
            let i2064 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2065 ← Zig.callR (math_rotr__anon_73568ece3220 i2064 (39 : BitVec 64))
            let i2066 ← pure (i2063 ^^^ i2065)
            let i2067 ← pure (Zig.addWrap i2058 i2066)
            let i2068 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i2069 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i2070 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2071 ← pure (i2069 ||| i2070)
            let i2072 ← pure (i2068 &&& i2071)
            let i2073 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i2074 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i2075 ← pure (i2073 &&& i2074)
            let i2076 ← pure (i2072 ||| i2075)
            let i2077 ← pure (Zig.addWrap i2067 i2076)
            let _i2078 ← Zig.store (α := BitVec 64) 8 i2057 i2077
            pure .br2028) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br2028 => (do
            match ← ((do
              let i2081 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i2082 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i2083 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2084 ← Zig.callR (math_rotr__anon_73568ece3220 i2083 (14 : BitVec 64))
              let i2085 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2086 ← Zig.callR (math_rotr__anon_73568ece3220 i2085 (18 : BitVec 64))
              let i2087 ← pure (i2084 ^^^ i2086)
              let i2088 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2089 ← Zig.callR (math_rotr__anon_73568ece3220 i2088 (41 : BitVec 64))
              let i2090 ← pure (i2087 ^^^ i2089)
              let i2091 ← pure (Zig.addWrap i2082 i2090)
              let i2092 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2093 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i2094 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i2095 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i2096 ← pure (i2094 ^^^ i2095)
              let i2097 ← pure (i2093 &&& i2096)
              let i2098 ← pure (i2092 ^^^ i2097)
              let i2099 ← pure (Zig.addWrap i2091 i2098)
              let i2100 ← pure (Zig.addWrap i2099 (8532644243296465576 : BitVec 64))
              let i2101 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (37 : BitVec 64)))
              let i2102 ← pure (Zig.addWrap i2100 i2101)
              let _i2103 ← Zig.store (α := BitVec 64) 8 i2081 i2102
              let i2104 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i2105 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i2106 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i2107 ← pure (Zig.addWrap i2105 i2106)
              let _i2108 ← Zig.store (α := BitVec 64) 8 i2104 i2107
              let i2109 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i2110 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i2111 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2112 ← Zig.callR (math_rotr__anon_73568ece3220 i2111 (28 : BitVec 64))
              let i2113 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2114 ← Zig.callR (math_rotr__anon_73568ece3220 i2113 (34 : BitVec 64))
              let i2115 ← pure (i2112 ^^^ i2114)
              let i2116 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2117 ← Zig.callR (math_rotr__anon_73568ece3220 i2116 (39 : BitVec 64))
              let i2118 ← pure (i2115 ^^^ i2117)
              let i2119 ← pure (Zig.addWrap i2110 i2118)
              let i2120 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i2121 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i2122 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2123 ← pure (i2121 ||| i2122)
              let i2124 ← pure (i2120 &&& i2123)
              let i2125 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i2126 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i2127 ← pure (i2125 &&& i2126)
              let i2128 ← pure (i2124 ||| i2127)
              let i2129 ← pure (Zig.addWrap i2119 i2128)
              let _i2130 ← Zig.store (α := BitVec 64) 8 i2109 i2129
              pure .br2080) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br2080 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2132 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1508 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i1509 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i1510 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i1511 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1512 ← Zig.callR (math_rotr__anon_73568ece3220 i1511 (14 : BitVec 64))
    let i1513 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1514 ← Zig.callR (math_rotr__anon_73568ece3220 i1513 (18 : BitVec 64))
    let i1515 ← pure (i1512 ^^^ i1514)
    let i1516 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1517 ← Zig.callR (math_rotr__anon_73568ece3220 i1516 (41 : BitVec 64))
    let i1518 ← pure (i1515 ^^^ i1517)
    let i1519 ← pure (Zig.addWrap i1510 i1518)
    let i1520 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1521 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1522 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i1523 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1524 ← pure (i1522 ^^^ i1523)
    let i1525 ← pure (i1521 &&& i1524)
    let i1526 ← pure (i1520 ^^^ i1525)
    let i1527 ← pure (Zig.addWrap i1519 i1526)
    let i1528 ← pure (Zig.addWrap i1527 (12683024718118986047 : BitVec 64))
    let i1529 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (26 : BitVec 64)))
    let i1530 ← pure (Zig.addWrap i1528 i1529)
    let _i1531 ← Zig.store (α := BitVec 64) 8 i1509 i1530
    let i1532 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i1533 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i1534 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i1535 ← pure (Zig.addWrap i1533 i1534)
    let _i1536 ← Zig.store (α := BitVec 64) 8 i1532 i1535
    let i1537 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i1538 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i1539 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1540 ← Zig.callR (math_rotr__anon_73568ece3220 i1539 (28 : BitVec 64))
    let i1541 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1542 ← Zig.callR (math_rotr__anon_73568ece3220 i1541 (34 : BitVec 64))
    let i1543 ← pure (i1540 ^^^ i1542)
    let i1544 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1545 ← Zig.callR (math_rotr__anon_73568ece3220 i1544 (39 : BitVec 64))
    let i1546 ← pure (i1543 ^^^ i1545)
    let i1547 ← pure (Zig.addWrap i1538 i1546)
    let i1548 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1549 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i1550 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1551 ← pure (i1549 ||| i1550)
    let i1552 ← pure (i1548 &&& i1551)
    let i1553 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i1554 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1555 ← pure (i1553 &&& i1554)
    let i1556 ← pure (i1552 ||| i1555)
    let i1557 ← pure (Zig.addWrap i1547 i1556)
    let _i1558 ← Zig.store (α := BitVec 64) 8 i1537 i1557
    pure .br1508) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br1508 => (do
    match ← ((do
      let i1561 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i1562 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i1563 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1564 ← Zig.callR (math_rotr__anon_73568ece3220 i1563 (14 : BitVec 64))
      let i1565 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1566 ← Zig.callR (math_rotr__anon_73568ece3220 i1565 (18 : BitVec 64))
      let i1567 ← pure (i1564 ^^^ i1566)
      let i1568 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1569 ← Zig.callR (math_rotr__anon_73568ece3220 i1568 (41 : BitVec 64))
      let i1570 ← pure (i1567 ^^^ i1569)
      let i1571 ← pure (Zig.addWrap i1562 i1570)
      let i1572 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1573 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1574 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i1575 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1576 ← pure (i1574 ^^^ i1575)
      let i1577 ← pure (i1573 &&& i1576)
      let i1578 ← pure (i1572 ^^^ i1577)
      let i1579 ← pure (Zig.addWrap i1571 i1578)
      let i1580 ← pure (Zig.addWrap i1579 (13788192230050041572 : BitVec 64))
      let i1581 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (27 : BitVec 64)))
      let i1582 ← pure (Zig.addWrap i1580 i1581)
      let _i1583 ← Zig.store (α := BitVec 64) 8 i1561 i1582
      let i1584 ← pure i152
      let i1585 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i1586 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i1587 ← pure (Zig.addWrap i1585 i1586)
      let _i1588 ← Zig.store (α := BitVec 64) 8 i1584 i1587
      let i1589 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i1590 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i1591 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1592 ← Zig.callR (math_rotr__anon_73568ece3220 i1591 (28 : BitVec 64))
      let i1593 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1594 ← Zig.callR (math_rotr__anon_73568ece3220 i1593 (34 : BitVec 64))
      let i1595 ← pure (i1592 ^^^ i1594)
      let i1596 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1597 ← Zig.callR (math_rotr__anon_73568ece3220 i1596 (39 : BitVec 64))
      let i1598 ← pure (i1595 ^^^ i1597)
      let i1599 ← pure (Zig.addWrap i1590 i1598)
      let i1600 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1601 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i1602 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1603 ← pure (i1601 ||| i1602)
      let i1604 ← pure (i1600 &&& i1603)
      let i1605 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i1606 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1607 ← pure (i1605 &&& i1606)
      let i1608 ← pure (i1604 ||| i1607)
      let i1609 ← pure (Zig.addWrap i1599 i1608)
      let _i1610 ← Zig.store (α := BitVec 64) 8 i1589 i1609
      pure .br1560) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br1560 => (do
      match ← ((do
        let i1613 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i1614 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i1615 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1616 ← Zig.callR (math_rotr__anon_73568ece3220 i1615 (14 : BitVec 64))
        let i1617 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1618 ← Zig.callR (math_rotr__anon_73568ece3220 i1617 (18 : BitVec 64))
        let i1619 ← pure (i1616 ^^^ i1618)
        let i1620 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1621 ← Zig.callR (math_rotr__anon_73568ece3220 i1620 (41 : BitVec 64))
        let i1622 ← pure (i1619 ^^^ i1621)
        let i1623 ← pure (Zig.addWrap i1614 i1622)
        let i1624 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1625 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1626 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i1627 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1628 ← pure (i1626 ^^^ i1627)
        let i1629 ← pure (i1625 &&& i1628)
        let i1630 ← pure (i1624 ^^^ i1629)
        let i1631 ← pure (Zig.addWrap i1623 i1630)
        let i1632 ← pure (Zig.addWrap i1631 (14330467153632333762 : BitVec 64))
        let i1633 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (28 : BitVec 64)))
        let i1634 ← pure (Zig.addWrap i1632 i1633)
        let _i1635 ← Zig.store (α := BitVec 64) 8 i1613 i1634
        let i1636 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i1637 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i1638 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i1639 ← pure (Zig.addWrap i1637 i1638)
        let _i1640 ← Zig.store (α := BitVec 64) 8 i1636 i1639
        let i1641 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i1642 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i1643 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1644 ← Zig.callR (math_rotr__anon_73568ece3220 i1643 (28 : BitVec 64))
        let i1645 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1646 ← Zig.callR (math_rotr__anon_73568ece3220 i1645 (34 : BitVec 64))
        let i1647 ← pure (i1644 ^^^ i1646)
        let i1648 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1649 ← Zig.callR (math_rotr__anon_73568ece3220 i1648 (39 : BitVec 64))
        let i1650 ← pure (i1647 ^^^ i1649)
        let i1651 ← pure (Zig.addWrap i1642 i1650)
        let i1652 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1653 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i1654 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1655 ← pure (i1653 ||| i1654)
        let i1656 ← pure (i1652 &&& i1655)
        let i1657 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i1658 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1659 ← pure (i1657 &&& i1658)
        let i1660 ← pure (i1656 ||| i1659)
        let i1661 ← pure (Zig.addWrap i1651 i1660)
        let _i1662 ← Zig.store (α := BitVec 64) 8 i1641 i1661
        pure .br1612) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br1612 => (do
        match ← ((do
          let i1665 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i1666 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i1667 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1668 ← Zig.callR (math_rotr__anon_73568ece3220 i1667 (14 : BitVec 64))
          let i1669 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1670 ← Zig.callR (math_rotr__anon_73568ece3220 i1669 (18 : BitVec 64))
          let i1671 ← pure (i1668 ^^^ i1670)
          let i1672 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1673 ← Zig.callR (math_rotr__anon_73568ece3220 i1672 (41 : BitVec 64))
          let i1674 ← pure (i1671 ^^^ i1673)
          let i1675 ← pure (Zig.addWrap i1666 i1674)
          let i1676 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1677 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1678 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i1679 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1680 ← pure (i1678 ^^^ i1679)
          let i1681 ← pure (i1677 &&& i1680)
          let i1682 ← pure (i1676 ^^^ i1681)
          let i1683 ← pure (Zig.addWrap i1675 i1682)
          let i1684 ← pure (Zig.addWrap i1683 (15395433587784984357 : BitVec 64))
          let i1685 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (29 : BitVec 64)))
          let i1686 ← pure (Zig.addWrap i1684 i1685)
          let _i1687 ← Zig.store (α := BitVec 64) 8 i1665 i1686
          let i1688 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i1689 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i1690 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i1691 ← pure (Zig.addWrap i1689 i1690)
          let _i1692 ← Zig.store (α := BitVec 64) 8 i1688 i1691
          let i1693 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i1694 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i1695 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1696 ← Zig.callR (math_rotr__anon_73568ece3220 i1695 (28 : BitVec 64))
          let i1697 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1698 ← Zig.callR (math_rotr__anon_73568ece3220 i1697 (34 : BitVec 64))
          let i1699 ← pure (i1696 ^^^ i1698)
          let i1700 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1701 ← Zig.callR (math_rotr__anon_73568ece3220 i1700 (39 : BitVec 64))
          let i1702 ← pure (i1699 ^^^ i1701)
          let i1703 ← pure (Zig.addWrap i1694 i1702)
          let i1704 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1705 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i1706 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1707 ← pure (i1705 ||| i1706)
          let i1708 ← pure (i1704 &&& i1707)
          let i1709 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i1710 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1711 ← pure (i1709 &&& i1710)
          let i1712 ← pure (i1708 ||| i1711)
          let i1713 ← pure (Zig.addWrap i1703 i1712)
          let _i1714 ← Zig.store (α := BitVec 64) 8 i1693 i1713
          pure .br1664) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br1664 => (do
          match ← ((do
            let i1717 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i1718 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i1719 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1720 ← Zig.callR (math_rotr__anon_73568ece3220 i1719 (14 : BitVec 64))
            let i1721 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1722 ← Zig.callR (math_rotr__anon_73568ece3220 i1721 (18 : BitVec 64))
            let i1723 ← pure (i1720 ^^^ i1722)
            let i1724 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1725 ← Zig.callR (math_rotr__anon_73568ece3220 i1724 (41 : BitVec 64))
            let i1726 ← pure (i1723 ^^^ i1725)
            let i1727 ← pure (Zig.addWrap i1718 i1726)
            let i1728 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1729 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1730 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i1731 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1732 ← pure (i1730 ^^^ i1731)
            let i1733 ← pure (i1729 &&& i1732)
            let i1734 ← pure (i1728 ^^^ i1733)
            let i1735 ← pure (Zig.addWrap i1727 i1734)
            let i1736 ← pure (Zig.addWrap i1735 (489312712824947311 : BitVec 64))
            let i1737 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (30 : BitVec 64)))
            let i1738 ← pure (Zig.addWrap i1736 i1737)
            let _i1739 ← Zig.store (α := BitVec 64) 8 i1717 i1738
            let i1740 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i1741 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i1742 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i1743 ← pure (Zig.addWrap i1741 i1742)
            let _i1744 ← Zig.store (α := BitVec 64) 8 i1740 i1743
            let i1745 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i1746 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i1747 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1748 ← Zig.callR (math_rotr__anon_73568ece3220 i1747 (28 : BitVec 64))
            let i1749 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1750 ← Zig.callR (math_rotr__anon_73568ece3220 i1749 (34 : BitVec 64))
            let i1751 ← pure (i1748 ^^^ i1750)
            let i1752 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1753 ← Zig.callR (math_rotr__anon_73568ece3220 i1752 (39 : BitVec 64))
            let i1754 ← pure (i1751 ^^^ i1753)
            let i1755 ← pure (Zig.addWrap i1746 i1754)
            let i1756 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1757 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i1758 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1759 ← pure (i1757 ||| i1758)
            let i1760 ← pure (i1756 &&& i1759)
            let i1761 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i1762 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1763 ← pure (i1761 &&& i1762)
            let i1764 ← pure (i1760 ||| i1763)
            let i1765 ← pure (Zig.addWrap i1755 i1764)
            let _i1766 ← Zig.store (α := BitVec 64) 8 i1745 i1765
            pure .br1716) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br1716 => (do
            match ← ((do
              let i1769 ← pure i152
              let i1770 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i1771 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1772 ← Zig.callR (math_rotr__anon_73568ece3220 i1771 (14 : BitVec 64))
              let i1773 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1774 ← Zig.callR (math_rotr__anon_73568ece3220 i1773 (18 : BitVec 64))
              let i1775 ← pure (i1772 ^^^ i1774)
              let i1776 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1777 ← Zig.callR (math_rotr__anon_73568ece3220 i1776 (41 : BitVec 64))
              let i1778 ← pure (i1775 ^^^ i1777)
              let i1779 ← pure (Zig.addWrap i1770 i1778)
              let i1780 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1781 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1782 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i1783 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1784 ← pure (i1782 ^^^ i1783)
              let i1785 ← pure (i1781 &&& i1784)
              let i1786 ← pure (i1780 ^^^ i1785)
              let i1787 ← pure (Zig.addWrap i1779 i1786)
              let i1788 ← pure (Zig.addWrap i1787 (1452737877330783856 : BitVec 64))
              let i1789 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (31 : BitVec 64)))
              let i1790 ← pure (Zig.addWrap i1788 i1789)
              let _i1791 ← Zig.store (α := BitVec 64) 8 i1769 i1790
              let i1792 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i1793 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i1794 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i1795 ← pure (Zig.addWrap i1793 i1794)
              let _i1796 ← Zig.store (α := BitVec 64) 8 i1792 i1795
              let i1797 ← pure i152
              let i1798 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i1799 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1800 ← Zig.callR (math_rotr__anon_73568ece3220 i1799 (28 : BitVec 64))
              let i1801 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1802 ← Zig.callR (math_rotr__anon_73568ece3220 i1801 (34 : BitVec 64))
              let i1803 ← pure (i1800 ^^^ i1802)
              let i1804 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1805 ← Zig.callR (math_rotr__anon_73568ece3220 i1804 (39 : BitVec 64))
              let i1806 ← pure (i1803 ^^^ i1805)
              let i1807 ← pure (Zig.addWrap i1798 i1806)
              let i1808 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1809 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i1810 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1811 ← pure (i1809 ||| i1810)
              let i1812 ← pure (i1808 &&& i1811)
              let i1813 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i1814 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1815 ← pure (i1813 &&& i1814)
              let i1816 ← pure (i1812 ||| i1815)
              let i1817 ← pure (Zig.addWrap i1807 i1816)
              let _i1818 ← Zig.store (α := BitVec 64) 8 i1797 i1817
              pure .br1768) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br1768 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1820 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1196 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i1197 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i1198 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i1199 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1200 ← Zig.callR (math_rotr__anon_73568ece3220 i1199 (14 : BitVec 64))
    let i1201 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1202 ← Zig.callR (math_rotr__anon_73568ece3220 i1201 (18 : BitVec 64))
    let i1203 ← pure (i1200 ^^^ i1202)
    let i1204 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1205 ← Zig.callR (math_rotr__anon_73568ece3220 i1204 (41 : BitVec 64))
    let i1206 ← pure (i1203 ^^^ i1205)
    let i1207 ← pure (Zig.addWrap i1198 i1206)
    let i1208 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1209 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i1210 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i1211 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i1212 ← pure (i1210 ^^^ i1211)
    let i1213 ← pure (i1209 &&& i1212)
    let i1214 ← pure (i1208 ^^^ i1213)
    let i1215 ← pure (Zig.addWrap i1207 i1214)
    let i1216 ← pure (Zig.addWrap i1215 (3308224258029322869 : BitVec 64))
    let i1217 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (20 : BitVec 64)))
    let i1218 ← pure (Zig.addWrap i1216 i1217)
    let _i1219 ← Zig.store (α := BitVec 64) 8 i1197 i1218
    let i1220 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i1221 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i1222 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i1223 ← pure (Zig.addWrap i1221 i1222)
    let _i1224 ← Zig.store (α := BitVec 64) 8 i1220 i1223
    let i1225 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i1226 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i1227 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1228 ← Zig.callR (math_rotr__anon_73568ece3220 i1227 (28 : BitVec 64))
    let i1229 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1230 ← Zig.callR (math_rotr__anon_73568ece3220 i1229 (34 : BitVec 64))
    let i1231 ← pure (i1228 ^^^ i1230)
    let i1232 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1233 ← Zig.callR (math_rotr__anon_73568ece3220 i1232 (39 : BitVec 64))
    let i1234 ← pure (i1231 ^^^ i1233)
    let i1235 ← pure (Zig.addWrap i1226 i1234)
    let i1236 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i1237 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i1238 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1239 ← pure (i1237 ||| i1238)
    let i1240 ← pure (i1236 &&& i1239)
    let i1241 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i1242 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i1243 ← pure (i1241 &&& i1242)
    let i1244 ← pure (i1240 ||| i1243)
    let i1245 ← pure (Zig.addWrap i1235 i1244)
    let _i1246 ← Zig.store (α := BitVec 64) 8 i1225 i1245
    pure .br1196) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br1196 => (do
    match ← ((do
      let i1249 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i1250 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i1251 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1252 ← Zig.callR (math_rotr__anon_73568ece3220 i1251 (14 : BitVec 64))
      let i1253 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1254 ← Zig.callR (math_rotr__anon_73568ece3220 i1253 (18 : BitVec 64))
      let i1255 ← pure (i1252 ^^^ i1254)
      let i1256 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1257 ← Zig.callR (math_rotr__anon_73568ece3220 i1256 (41 : BitVec 64))
      let i1258 ← pure (i1255 ^^^ i1257)
      let i1259 ← pure (Zig.addWrap i1250 i1258)
      let i1260 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1261 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i1262 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i1263 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i1264 ← pure (i1262 ^^^ i1263)
      let i1265 ← pure (i1261 &&& i1264)
      let i1266 ← pure (i1260 ^^^ i1265)
      let i1267 ← pure (Zig.addWrap i1259 i1266)
      let i1268 ← pure (Zig.addWrap i1267 (5365058923640841347 : BitVec 64))
      let i1269 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (21 : BitVec 64)))
      let i1270 ← pure (Zig.addWrap i1268 i1269)
      let _i1271 ← Zig.store (α := BitVec 64) 8 i1249 i1270
      let i1272 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i1273 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i1274 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i1275 ← pure (Zig.addWrap i1273 i1274)
      let _i1276 ← Zig.store (α := BitVec 64) 8 i1272 i1275
      let i1277 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i1278 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i1279 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1280 ← Zig.callR (math_rotr__anon_73568ece3220 i1279 (28 : BitVec 64))
      let i1281 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1282 ← Zig.callR (math_rotr__anon_73568ece3220 i1281 (34 : BitVec 64))
      let i1283 ← pure (i1280 ^^^ i1282)
      let i1284 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1285 ← Zig.callR (math_rotr__anon_73568ece3220 i1284 (39 : BitVec 64))
      let i1286 ← pure (i1283 ^^^ i1285)
      let i1287 ← pure (Zig.addWrap i1278 i1286)
      let i1288 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i1289 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i1290 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1291 ← pure (i1289 ||| i1290)
      let i1292 ← pure (i1288 &&& i1291)
      let i1293 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i1294 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i1295 ← pure (i1293 &&& i1294)
      let i1296 ← pure (i1292 ||| i1295)
      let i1297 ← pure (Zig.addWrap i1287 i1296)
      let _i1298 ← Zig.store (α := BitVec 64) 8 i1277 i1297
      pure .br1248) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br1248 => (do
      match ← ((do
        let i1301 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i1302 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i1303 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1304 ← Zig.callR (math_rotr__anon_73568ece3220 i1303 (14 : BitVec 64))
        let i1305 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1306 ← Zig.callR (math_rotr__anon_73568ece3220 i1305 (18 : BitVec 64))
        let i1307 ← pure (i1304 ^^^ i1306)
        let i1308 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1309 ← Zig.callR (math_rotr__anon_73568ece3220 i1308 (41 : BitVec 64))
        let i1310 ← pure (i1307 ^^^ i1309)
        let i1311 ← pure (Zig.addWrap i1302 i1310)
        let i1312 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1313 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1314 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i1315 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1316 ← pure (i1314 ^^^ i1315)
        let i1317 ← pure (i1313 &&& i1316)
        let i1318 ← pure (i1312 ^^^ i1317)
        let i1319 ← pure (Zig.addWrap i1311 i1318)
        let i1320 ← pure (Zig.addWrap i1319 (6679025012923562964 : BitVec 64))
        let i1321 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (22 : BitVec 64)))
        let i1322 ← pure (Zig.addWrap i1320 i1321)
        let _i1323 ← Zig.store (α := BitVec 64) 8 i1301 i1322
        let i1324 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i1325 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i1326 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i1327 ← pure (Zig.addWrap i1325 i1326)
        let _i1328 ← Zig.store (α := BitVec 64) 8 i1324 i1327
        let i1329 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i1330 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i1331 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1332 ← Zig.callR (math_rotr__anon_73568ece3220 i1331 (28 : BitVec 64))
        let i1333 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1334 ← Zig.callR (math_rotr__anon_73568ece3220 i1333 (34 : BitVec 64))
        let i1335 ← pure (i1332 ^^^ i1334)
        let i1336 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1337 ← Zig.callR (math_rotr__anon_73568ece3220 i1336 (39 : BitVec 64))
        let i1338 ← pure (i1335 ^^^ i1337)
        let i1339 ← pure (Zig.addWrap i1330 i1338)
        let i1340 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1341 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i1342 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1343 ← pure (i1341 ||| i1342)
        let i1344 ← pure (i1340 &&& i1343)
        let i1345 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i1346 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1347 ← pure (i1345 &&& i1346)
        let i1348 ← pure (i1344 ||| i1347)
        let i1349 ← pure (Zig.addWrap i1339 i1348)
        let _i1350 ← Zig.store (α := BitVec 64) 8 i1329 i1349
        pure .br1300) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br1300 => (do
        match ← ((do
          let i1353 ← pure i152
          let i1354 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i1355 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1356 ← Zig.callR (math_rotr__anon_73568ece3220 i1355 (14 : BitVec 64))
          let i1357 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1358 ← Zig.callR (math_rotr__anon_73568ece3220 i1357 (18 : BitVec 64))
          let i1359 ← pure (i1356 ^^^ i1358)
          let i1360 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1361 ← Zig.callR (math_rotr__anon_73568ece3220 i1360 (41 : BitVec 64))
          let i1362 ← pure (i1359 ^^^ i1361)
          let i1363 ← pure (Zig.addWrap i1354 i1362)
          let i1364 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1365 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1366 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i1367 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1368 ← pure (i1366 ^^^ i1367)
          let i1369 ← pure (i1365 &&& i1368)
          let i1370 ← pure (i1364 ^^^ i1369)
          let i1371 ← pure (Zig.addWrap i1363 i1370)
          let i1372 ← pure (Zig.addWrap i1371 (8573033837759648693 : BitVec 64))
          let i1373 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (23 : BitVec 64)))
          let i1374 ← pure (Zig.addWrap i1372 i1373)
          let _i1375 ← Zig.store (α := BitVec 64) 8 i1353 i1374
          let i1376 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i1377 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i1378 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i1379 ← pure (Zig.addWrap i1377 i1378)
          let _i1380 ← Zig.store (α := BitVec 64) 8 i1376 i1379
          let i1381 ← pure i152
          let i1382 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i1383 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1384 ← Zig.callR (math_rotr__anon_73568ece3220 i1383 (28 : BitVec 64))
          let i1385 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1386 ← Zig.callR (math_rotr__anon_73568ece3220 i1385 (34 : BitVec 64))
          let i1387 ← pure (i1384 ^^^ i1386)
          let i1388 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1389 ← Zig.callR (math_rotr__anon_73568ece3220 i1388 (39 : BitVec 64))
          let i1390 ← pure (i1387 ^^^ i1389)
          let i1391 ← pure (Zig.addWrap i1382 i1390)
          let i1392 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1393 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i1394 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1395 ← pure (i1393 ||| i1394)
          let i1396 ← pure (i1392 &&& i1395)
          let i1397 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i1398 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1399 ← pure (i1397 &&& i1398)
          let i1400 ← pure (i1396 ||| i1399)
          let i1401 ← pure (Zig.addWrap i1391 i1400)
          let _i1402 ← Zig.store (α := BitVec 64) 8 i1381 i1401
          pure .br1352) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br1352 => (do
          match ← ((do
            let i1405 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i1406 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i1407 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1408 ← Zig.callR (math_rotr__anon_73568ece3220 i1407 (14 : BitVec 64))
            let i1409 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1410 ← Zig.callR (math_rotr__anon_73568ece3220 i1409 (18 : BitVec 64))
            let i1411 ← pure (i1408 ^^^ i1410)
            let i1412 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1413 ← Zig.callR (math_rotr__anon_73568ece3220 i1412 (41 : BitVec 64))
            let i1414 ← pure (i1411 ^^^ i1413)
            let i1415 ← pure (Zig.addWrap i1406 i1414)
            let i1416 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1417 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1418 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i1419 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1420 ← pure (i1418 ^^^ i1419)
            let i1421 ← pure (i1417 &&& i1420)
            let i1422 ← pure (i1416 ^^^ i1421)
            let i1423 ← pure (Zig.addWrap i1415 i1422)
            let i1424 ← pure (Zig.addWrap i1423 (10970295158949994411 : BitVec 64))
            let i1425 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (24 : BitVec 64)))
            let i1426 ← pure (Zig.addWrap i1424 i1425)
            let _i1427 ← Zig.store (α := BitVec 64) 8 i1405 i1426
            let i1428 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i1429 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i1430 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i1431 ← pure (Zig.addWrap i1429 i1430)
            let _i1432 ← Zig.store (α := BitVec 64) 8 i1428 i1431
            let i1433 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i1434 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i1435 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1436 ← Zig.callR (math_rotr__anon_73568ece3220 i1435 (28 : BitVec 64))
            let i1437 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1438 ← Zig.callR (math_rotr__anon_73568ece3220 i1437 (34 : BitVec 64))
            let i1439 ← pure (i1436 ^^^ i1438)
            let i1440 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1441 ← Zig.callR (math_rotr__anon_73568ece3220 i1440 (39 : BitVec 64))
            let i1442 ← pure (i1439 ^^^ i1441)
            let i1443 ← pure (Zig.addWrap i1434 i1442)
            let i1444 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1445 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i1446 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1447 ← pure (i1445 ||| i1446)
            let i1448 ← pure (i1444 &&& i1447)
            let i1449 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i1450 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1451 ← pure (i1449 &&& i1450)
            let i1452 ← pure (i1448 ||| i1451)
            let i1453 ← pure (Zig.addWrap i1443 i1452)
            let _i1454 ← Zig.store (α := BitVec 64) 8 i1433 i1453
            pure .br1404) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br1404 => (do
            match ← ((do
              let i1457 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i1458 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i1459 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1460 ← Zig.callR (math_rotr__anon_73568ece3220 i1459 (14 : BitVec 64))
              let i1461 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1462 ← Zig.callR (math_rotr__anon_73568ece3220 i1461 (18 : BitVec 64))
              let i1463 ← pure (i1460 ^^^ i1462)
              let i1464 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1465 ← Zig.callR (math_rotr__anon_73568ece3220 i1464 (41 : BitVec 64))
              let i1466 ← pure (i1463 ^^^ i1465)
              let i1467 ← pure (Zig.addWrap i1458 i1466)
              let i1468 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1469 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1470 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i1471 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1472 ← pure (i1470 ^^^ i1471)
              let i1473 ← pure (i1469 &&& i1472)
              let i1474 ← pure (i1468 ^^^ i1473)
              let i1475 ← pure (Zig.addWrap i1467 i1474)
              let i1476 ← pure (Zig.addWrap i1475 (12119686244451234320 : BitVec 64))
              let i1477 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (25 : BitVec 64)))
              let i1478 ← pure (Zig.addWrap i1476 i1477)
              let _i1479 ← Zig.store (α := BitVec 64) 8 i1457 i1478
              let i1480 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i1481 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i1482 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i1483 ← pure (Zig.addWrap i1481 i1482)
              let _i1484 ← Zig.store (α := BitVec 64) 8 i1480 i1483
              let i1485 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i1486 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i1487 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1488 ← Zig.callR (math_rotr__anon_73568ece3220 i1487 (28 : BitVec 64))
              let i1489 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1490 ← Zig.callR (math_rotr__anon_73568ece3220 i1489 (34 : BitVec 64))
              let i1491 ← pure (i1488 ^^^ i1490)
              let i1492 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1493 ← Zig.callR (math_rotr__anon_73568ece3220 i1492 (39 : BitVec 64))
              let i1494 ← pure (i1491 ^^^ i1493)
              let i1495 ← pure (Zig.addWrap i1486 i1494)
              let i1496 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1497 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i1498 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1499 ← pure (i1497 ||| i1498)
              let i1500 ← pure (i1496 &&& i1499)
              let i1501 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i1502 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1503 ← pure (i1501 &&& i1502)
              let i1504 ← pure (i1500 ||| i1503)
              let i1505 ← pure (Zig.addWrap i1495 i1504)
              let _i1506 ← Zig.store (α := BitVec 64) 8 i1485 i1505
              pure .br1456) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br1456 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1508 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part884 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i885 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i886 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i887 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i888 ← Zig.callR (math_rotr__anon_73568ece3220 i887 (14 : BitVec 64))
    let i889 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i890 ← Zig.callR (math_rotr__anon_73568ece3220 i889 (18 : BitVec 64))
    let i891 ← pure (i888 ^^^ i890)
    let i892 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i893 ← Zig.callR (math_rotr__anon_73568ece3220 i892 (41 : BitVec 64))
    let i894 ← pure (i891 ^^^ i893)
    let i895 ← pure (Zig.addWrap i886 i894)
    let i896 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i897 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i898 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i899 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i900 ← pure (i898 ^^^ i899)
    let i901 ← pure (i897 &&& i900)
    let i902 ← pure (i896 ^^^ i901)
    let i903 ← pure (Zig.addWrap i895 i902)
    let i904 ← pure (Zig.addWrap i903 (11230858885718282805 : BitVec 64))
    let i905 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (14 : BitVec 64)))
    let i906 ← pure (Zig.addWrap i904 i905)
    let _i907 ← Zig.store (α := BitVec 64) 8 i885 i906
    let i908 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i909 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i910 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i911 ← pure (Zig.addWrap i909 i910)
    let _i912 ← Zig.store (α := BitVec 64) 8 i908 i911
    let i913 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i914 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i915 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i916 ← Zig.callR (math_rotr__anon_73568ece3220 i915 (28 : BitVec 64))
    let i917 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i918 ← Zig.callR (math_rotr__anon_73568ece3220 i917 (34 : BitVec 64))
    let i919 ← pure (i916 ^^^ i918)
    let i920 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i921 ← Zig.callR (math_rotr__anon_73568ece3220 i920 (39 : BitVec 64))
    let i922 ← pure (i919 ^^^ i921)
    let i923 ← pure (Zig.addWrap i914 i922)
    let i924 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i925 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i926 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i927 ← pure (i925 ||| i926)
    let i928 ← pure (i924 &&& i927)
    let i929 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i930 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i931 ← pure (i929 &&& i930)
    let i932 ← pure (i928 ||| i931)
    let i933 ← pure (Zig.addWrap i923 i932)
    let _i934 ← Zig.store (α := BitVec 64) 8 i913 i933
    pure .br884) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br884 => (do
    match ← ((do
      let i937 ← pure i152
      let i938 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i939 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i940 ← Zig.callR (math_rotr__anon_73568ece3220 i939 (14 : BitVec 64))
      let i941 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i942 ← Zig.callR (math_rotr__anon_73568ece3220 i941 (18 : BitVec 64))
      let i943 ← pure (i940 ^^^ i942)
      let i944 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i945 ← Zig.callR (math_rotr__anon_73568ece3220 i944 (41 : BitVec 64))
      let i946 ← pure (i943 ^^^ i945)
      let i947 ← pure (Zig.addWrap i938 i946)
      let i948 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i949 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i950 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i951 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i952 ← pure (i950 ^^^ i951)
      let i953 ← pure (i949 &&& i952)
      let i954 ← pure (i948 ^^^ i953)
      let i955 ← pure (Zig.addWrap i947 i954)
      let i956 ← pure (Zig.addWrap i955 (13951009754708518548 : BitVec 64))
      let i957 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (15 : BitVec 64)))
      let i958 ← pure (Zig.addWrap i956 i957)
      let _i959 ← Zig.store (α := BitVec 64) 8 i937 i958
      let i960 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i961 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i962 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i963 ← pure (Zig.addWrap i961 i962)
      let _i964 ← Zig.store (α := BitVec 64) 8 i960 i963
      let i965 ← pure i152
      let i966 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i967 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i968 ← Zig.callR (math_rotr__anon_73568ece3220 i967 (28 : BitVec 64))
      let i969 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i970 ← Zig.callR (math_rotr__anon_73568ece3220 i969 (34 : BitVec 64))
      let i971 ← pure (i968 ^^^ i970)
      let i972 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i973 ← Zig.callR (math_rotr__anon_73568ece3220 i972 (39 : BitVec 64))
      let i974 ← pure (i971 ^^^ i973)
      let i975 ← pure (Zig.addWrap i966 i974)
      let i976 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i977 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i978 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i979 ← pure (i977 ||| i978)
      let i980 ← pure (i976 &&& i979)
      let i981 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i982 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i983 ← pure (i981 &&& i982)
      let i984 ← pure (i980 ||| i983)
      let i985 ← pure (Zig.addWrap i975 i984)
      let _i986 ← Zig.store (α := BitVec 64) 8 i965 i985
      pure .br936) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br936 => (do
      match ← ((do
        let i989 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i990 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i991 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i992 ← Zig.callR (math_rotr__anon_73568ece3220 i991 (14 : BitVec 64))
        let i993 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i994 ← Zig.callR (math_rotr__anon_73568ece3220 i993 (18 : BitVec 64))
        let i995 ← pure (i992 ^^^ i994)
        let i996 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i997 ← Zig.callR (math_rotr__anon_73568ece3220 i996 (41 : BitVec 64))
        let i998 ← pure (i995 ^^^ i997)
        let i999 ← pure (Zig.addWrap i990 i998)
        let i1000 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1001 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i1002 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i1003 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i1004 ← pure (i1002 ^^^ i1003)
        let i1005 ← pure (i1001 &&& i1004)
        let i1006 ← pure (i1000 ^^^ i1005)
        let i1007 ← pure (Zig.addWrap i999 i1006)
        let i1008 ← pure (Zig.addWrap i1007 (16472876342353939154 : BitVec 64))
        let i1009 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (16 : BitVec 64)))
        let i1010 ← pure (Zig.addWrap i1008 i1009)
        let _i1011 ← Zig.store (α := BitVec 64) 8 i989 i1010
        let i1012 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i1013 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i1014 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i1015 ← pure (Zig.addWrap i1013 i1014)
        let _i1016 ← Zig.store (α := BitVec 64) 8 i1012 i1015
        let i1017 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i1018 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i1019 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1020 ← Zig.callR (math_rotr__anon_73568ece3220 i1019 (28 : BitVec 64))
        let i1021 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1022 ← Zig.callR (math_rotr__anon_73568ece3220 i1021 (34 : BitVec 64))
        let i1023 ← pure (i1020 ^^^ i1022)
        let i1024 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1025 ← Zig.callR (math_rotr__anon_73568ece3220 i1024 (39 : BitVec 64))
        let i1026 ← pure (i1023 ^^^ i1025)
        let i1027 ← pure (Zig.addWrap i1018 i1026)
        let i1028 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i1029 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i1030 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1031 ← pure (i1029 ||| i1030)
        let i1032 ← pure (i1028 &&& i1031)
        let i1033 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i1034 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i1035 ← pure (i1033 &&& i1034)
        let i1036 ← pure (i1032 ||| i1035)
        let i1037 ← pure (Zig.addWrap i1027 i1036)
        let _i1038 ← Zig.store (α := BitVec 64) 8 i1017 i1037
        pure .br988) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br988 => (do
        match ← ((do
          let i1041 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i1042 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i1043 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1044 ← Zig.callR (math_rotr__anon_73568ece3220 i1043 (14 : BitVec 64))
          let i1045 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1046 ← Zig.callR (math_rotr__anon_73568ece3220 i1045 (18 : BitVec 64))
          let i1047 ← pure (i1044 ^^^ i1046)
          let i1048 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1049 ← Zig.callR (math_rotr__anon_73568ece3220 i1048 (41 : BitVec 64))
          let i1050 ← pure (i1047 ^^^ i1049)
          let i1051 ← pure (Zig.addWrap i1042 i1050)
          let i1052 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1053 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i1054 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i1055 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i1056 ← pure (i1054 ^^^ i1055)
          let i1057 ← pure (i1053 &&& i1056)
          let i1058 ← pure (i1052 ^^^ i1057)
          let i1059 ← pure (Zig.addWrap i1051 i1058)
          let i1060 ← pure (Zig.addWrap i1059 (17275323862435702243 : BitVec 64))
          let i1061 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (17 : BitVec 64)))
          let i1062 ← pure (Zig.addWrap i1060 i1061)
          let _i1063 ← Zig.store (α := BitVec 64) 8 i1041 i1062
          let i1064 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i1065 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i1066 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i1067 ← pure (Zig.addWrap i1065 i1066)
          let _i1068 ← Zig.store (α := BitVec 64) 8 i1064 i1067
          let i1069 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i1070 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i1071 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1072 ← Zig.callR (math_rotr__anon_73568ece3220 i1071 (28 : BitVec 64))
          let i1073 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1074 ← Zig.callR (math_rotr__anon_73568ece3220 i1073 (34 : BitVec 64))
          let i1075 ← pure (i1072 ^^^ i1074)
          let i1076 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1077 ← Zig.callR (math_rotr__anon_73568ece3220 i1076 (39 : BitVec 64))
          let i1078 ← pure (i1075 ^^^ i1077)
          let i1079 ← pure (Zig.addWrap i1070 i1078)
          let i1080 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i1081 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i1082 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1083 ← pure (i1081 ||| i1082)
          let i1084 ← pure (i1080 &&& i1083)
          let i1085 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i1086 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i1087 ← pure (i1085 &&& i1086)
          let i1088 ← pure (i1084 ||| i1087)
          let i1089 ← pure (Zig.addWrap i1079 i1088)
          let _i1090 ← Zig.store (α := BitVec 64) 8 i1069 i1089
          pure .br1040) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br1040 => (do
          match ← ((do
            let i1093 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i1094 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i1095 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1096 ← Zig.callR (math_rotr__anon_73568ece3220 i1095 (14 : BitVec 64))
            let i1097 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1098 ← Zig.callR (math_rotr__anon_73568ece3220 i1097 (18 : BitVec 64))
            let i1099 ← pure (i1096 ^^^ i1098)
            let i1100 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1101 ← Zig.callR (math_rotr__anon_73568ece3220 i1100 (41 : BitVec 64))
            let i1102 ← pure (i1099 ^^^ i1101)
            let i1103 ← pure (Zig.addWrap i1094 i1102)
            let i1104 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1105 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i1106 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i1107 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i1108 ← pure (i1106 ^^^ i1107)
            let i1109 ← pure (i1105 &&& i1108)
            let i1110 ← pure (i1104 ^^^ i1109)
            let i1111 ← pure (Zig.addWrap i1103 i1110)
            let i1112 ← pure (Zig.addWrap i1111 (1135362057144423861 : BitVec 64))
            let i1113 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (18 : BitVec 64)))
            let i1114 ← pure (Zig.addWrap i1112 i1113)
            let _i1115 ← Zig.store (α := BitVec 64) 8 i1093 i1114
            let i1116 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i1117 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i1118 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i1119 ← pure (Zig.addWrap i1117 i1118)
            let _i1120 ← Zig.store (α := BitVec 64) 8 i1116 i1119
            let i1121 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i1122 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i1123 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1124 ← Zig.callR (math_rotr__anon_73568ece3220 i1123 (28 : BitVec 64))
            let i1125 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1126 ← Zig.callR (math_rotr__anon_73568ece3220 i1125 (34 : BitVec 64))
            let i1127 ← pure (i1124 ^^^ i1126)
            let i1128 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1129 ← Zig.callR (math_rotr__anon_73568ece3220 i1128 (39 : BitVec 64))
            let i1130 ← pure (i1127 ^^^ i1129)
            let i1131 ← pure (Zig.addWrap i1122 i1130)
            let i1132 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i1133 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i1134 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1135 ← pure (i1133 ||| i1134)
            let i1136 ← pure (i1132 &&& i1135)
            let i1137 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i1138 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i1139 ← pure (i1137 &&& i1138)
            let i1140 ← pure (i1136 ||| i1139)
            let i1141 ← pure (Zig.addWrap i1131 i1140)
            let _i1142 ← Zig.store (α := BitVec 64) 8 i1121 i1141
            pure .br1092) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br1092 => (do
            match ← ((do
              let i1145 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i1146 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i1147 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1148 ← Zig.callR (math_rotr__anon_73568ece3220 i1147 (14 : BitVec 64))
              let i1149 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1150 ← Zig.callR (math_rotr__anon_73568ece3220 i1149 (18 : BitVec 64))
              let i1151 ← pure (i1148 ^^^ i1150)
              let i1152 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1153 ← Zig.callR (math_rotr__anon_73568ece3220 i1152 (41 : BitVec 64))
              let i1154 ← pure (i1151 ^^^ i1153)
              let i1155 ← pure (Zig.addWrap i1146 i1154)
              let i1156 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1157 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i1158 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i1159 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i1160 ← pure (i1158 ^^^ i1159)
              let i1161 ← pure (i1157 &&& i1160)
              let i1162 ← pure (i1156 ^^^ i1161)
              let i1163 ← pure (Zig.addWrap i1155 i1162)
              let i1164 ← pure (Zig.addWrap i1163 (2597628984639134821 : BitVec 64))
              let i1165 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (19 : BitVec 64)))
              let i1166 ← pure (Zig.addWrap i1164 i1165)
              let _i1167 ← Zig.store (α := BitVec 64) 8 i1145 i1166
              let i1168 ← pure i152
              let i1169 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i1170 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i1171 ← pure (Zig.addWrap i1169 i1170)
              let _i1172 ← Zig.store (α := BitVec 64) 8 i1168 i1171
              let i1173 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i1174 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i1175 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1176 ← Zig.callR (math_rotr__anon_73568ece3220 i1175 (28 : BitVec 64))
              let i1177 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1178 ← Zig.callR (math_rotr__anon_73568ece3220 i1177 (34 : BitVec 64))
              let i1179 ← pure (i1176 ^^^ i1178)
              let i1180 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1181 ← Zig.callR (math_rotr__anon_73568ece3220 i1180 (39 : BitVec 64))
              let i1182 ← pure (i1179 ^^^ i1181)
              let i1183 ← pure (Zig.addWrap i1174 i1182)
              let i1184 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i1185 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i1186 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1187 ← pure (i1185 ||| i1186)
              let i1188 ← pure (i1184 &&& i1187)
              let i1189 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i1190 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i1191 ← pure (i1189 &&& i1190)
              let i1192 ← pure (i1188 ||| i1191)
              let i1193 ← pure (Zig.addWrap i1183 i1192)
              let _i1194 ← Zig.store (α := BitVec 64) 8 i1173 i1193
              pure .br1144) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br1144 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1196 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part572 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i573 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i574 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i575 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i576 ← Zig.callR (math_rotr__anon_73568ece3220 i575 (14 : BitVec 64))
    let i577 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i578 ← Zig.callR (math_rotr__anon_73568ece3220 i577 (18 : BitVec 64))
    let i579 ← pure (i576 ^^^ i578)
    let i580 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i581 ← Zig.callR (math_rotr__anon_73568ece3220 i580 (41 : BitVec 64))
    let i582 ← pure (i579 ^^^ i581)
    let i583 ← pure (Zig.addWrap i574 i582)
    let i584 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i585 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i586 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i587 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i588 ← pure (i586 ^^^ i587)
    let i589 ← pure (i585 &&& i588)
    let i590 ← pure (i584 ^^^ i589)
    let i591 ← pure (Zig.addWrap i583 i590)
    let i592 ← pure (Zig.addWrap i591 (15566598209576043074 : BitVec 64))
    let i593 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (8 : BitVec 64)))
    let i594 ← pure (Zig.addWrap i592 i593)
    let _i595 ← Zig.store (α := BitVec 64) 8 i573 i594
    let i596 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
    let i597 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i598 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i599 ← pure (Zig.addWrap i597 i598)
    let _i600 ← Zig.store (α := BitVec 64) 8 i596 i599
    let i601 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
    let i602 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i603 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i604 ← Zig.callR (math_rotr__anon_73568ece3220 i603 (28 : BitVec 64))
    let i605 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i606 ← Zig.callR (math_rotr__anon_73568ece3220 i605 (34 : BitVec 64))
    let i607 ← pure (i604 ^^^ i606)
    let i608 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i609 ← Zig.callR (math_rotr__anon_73568ece3220 i608 (39 : BitVec 64))
    let i610 ← pure (i607 ^^^ i609)
    let i611 ← pure (Zig.addWrap i602 i610)
    let i612 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i613 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i614 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i615 ← pure (i613 ||| i614)
    let i616 ← pure (i612 &&& i615)
    let i617 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i618 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i619 ← pure (i617 &&& i618)
    let i620 ← pure (i616 ||| i619)
    let i621 ← pure (Zig.addWrap i611 i620)
    let _i622 ← Zig.store (α := BitVec 64) 8 i601 i621
    pure .br572) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br572 => (do
    match ← ((do
      let i625 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i626 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i627 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i628 ← Zig.callR (math_rotr__anon_73568ece3220 i627 (14 : BitVec 64))
      let i629 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i630 ← Zig.callR (math_rotr__anon_73568ece3220 i629 (18 : BitVec 64))
      let i631 ← pure (i628 ^^^ i630)
      let i632 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i633 ← Zig.callR (math_rotr__anon_73568ece3220 i632 (41 : BitVec 64))
      let i634 ← pure (i631 ^^^ i633)
      let i635 ← pure (Zig.addWrap i626 i634)
      let i636 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i637 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i638 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i639 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i640 ← pure (i638 ^^^ i639)
      let i641 ← pure (i637 &&& i640)
      let i642 ← pure (i636 ^^^ i641)
      let i643 ← pure (Zig.addWrap i635 i642)
      let i644 ← pure (Zig.addWrap i643 (1334009975649890238 : BitVec 64))
      let i645 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (9 : BitVec 64)))
      let i646 ← pure (Zig.addWrap i644 i645)
      let _i647 ← Zig.store (α := BitVec 64) 8 i625 i646
      let i648 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
      let i649 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i650 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i651 ← pure (Zig.addWrap i649 i650)
      let _i652 ← Zig.store (α := BitVec 64) 8 i648 i651
      let i653 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
      let i654 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i655 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i656 ← Zig.callR (math_rotr__anon_73568ece3220 i655 (28 : BitVec 64))
      let i657 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i658 ← Zig.callR (math_rotr__anon_73568ece3220 i657 (34 : BitVec 64))
      let i659 ← pure (i656 ^^^ i658)
      let i660 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i661 ← Zig.callR (math_rotr__anon_73568ece3220 i660 (39 : BitVec 64))
      let i662 ← pure (i659 ^^^ i661)
      let i663 ← pure (Zig.addWrap i654 i662)
      let i664 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i665 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i666 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i667 ← pure (i665 ||| i666)
      let i668 ← pure (i664 &&& i667)
      let i669 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i670 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i671 ← pure (i669 &&& i670)
      let i672 ← pure (i668 ||| i671)
      let i673 ← pure (Zig.addWrap i663 i672)
      let _i674 ← Zig.store (α := BitVec 64) 8 i653 i673
      pure .br624) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br624 => (do
      match ← ((do
        let i677 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i678 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i679 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i680 ← Zig.callR (math_rotr__anon_73568ece3220 i679 (14 : BitVec 64))
        let i681 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i682 ← Zig.callR (math_rotr__anon_73568ece3220 i681 (18 : BitVec 64))
        let i683 ← pure (i680 ^^^ i682)
        let i684 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i685 ← Zig.callR (math_rotr__anon_73568ece3220 i684 (41 : BitVec 64))
        let i686 ← pure (i683 ^^^ i685)
        let i687 ← pure (Zig.addWrap i678 i686)
        let i688 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i689 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i690 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i691 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i692 ← pure (i690 ^^^ i691)
        let i693 ← pure (i689 &&& i692)
        let i694 ← pure (i688 ^^^ i693)
        let i695 ← pure (Zig.addWrap i687 i694)
        let i696 ← pure (Zig.addWrap i695 (2608012711638119052 : BitVec 64))
        let i697 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (10 : BitVec 64)))
        let i698 ← pure (Zig.addWrap i696 i697)
        let _i699 ← Zig.store (α := BitVec 64) 8 i677 i698
        let i700 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
        let i701 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i702 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i703 ← pure (Zig.addWrap i701 i702)
        let _i704 ← Zig.store (α := BitVec 64) 8 i700 i703
        let i705 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
        let i706 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i707 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i708 ← Zig.callR (math_rotr__anon_73568ece3220 i707 (28 : BitVec 64))
        let i709 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i710 ← Zig.callR (math_rotr__anon_73568ece3220 i709 (34 : BitVec 64))
        let i711 ← pure (i708 ^^^ i710)
        let i712 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i713 ← Zig.callR (math_rotr__anon_73568ece3220 i712 (39 : BitVec 64))
        let i714 ← pure (i711 ^^^ i713)
        let i715 ← pure (Zig.addWrap i706 i714)
        let i716 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i717 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i718 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i719 ← pure (i717 ||| i718)
        let i720 ← pure (i716 &&& i719)
        let i721 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i722 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i723 ← pure (i721 &&& i722)
        let i724 ← pure (i720 ||| i723)
        let i725 ← pure (Zig.addWrap i715 i724)
        let _i726 ← Zig.store (α := BitVec 64) 8 i705 i725
        pure .br676) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br676 => (do
        match ← ((do
          let i729 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i730 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i731 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i732 ← Zig.callR (math_rotr__anon_73568ece3220 i731 (14 : BitVec 64))
          let i733 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i734 ← Zig.callR (math_rotr__anon_73568ece3220 i733 (18 : BitVec 64))
          let i735 ← pure (i732 ^^^ i734)
          let i736 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i737 ← Zig.callR (math_rotr__anon_73568ece3220 i736 (41 : BitVec 64))
          let i738 ← pure (i735 ^^^ i737)
          let i739 ← pure (Zig.addWrap i730 i738)
          let i740 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i741 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i742 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i743 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i744 ← pure (i742 ^^^ i743)
          let i745 ← pure (i741 &&& i744)
          let i746 ← pure (i740 ^^^ i745)
          let i747 ← pure (Zig.addWrap i739 i746)
          let i748 ← pure (Zig.addWrap i747 (6128411473006802146 : BitVec 64))
          let i749 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (11 : BitVec 64)))
          let i750 ← pure (Zig.addWrap i748 i749)
          let _i751 ← Zig.store (α := BitVec 64) 8 i729 i750
          let i752 ← pure i152
          let i753 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i754 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i755 ← pure (Zig.addWrap i753 i754)
          let _i756 ← Zig.store (α := BitVec 64) 8 i752 i755
          let i757 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
          let i758 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i759 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i760 ← Zig.callR (math_rotr__anon_73568ece3220 i759 (28 : BitVec 64))
          let i761 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i762 ← Zig.callR (math_rotr__anon_73568ece3220 i761 (34 : BitVec 64))
          let i763 ← pure (i760 ^^^ i762)
          let i764 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i765 ← Zig.callR (math_rotr__anon_73568ece3220 i764 (39 : BitVec 64))
          let i766 ← pure (i763 ^^^ i765)
          let i767 ← pure (Zig.addWrap i758 i766)
          let i768 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i769 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i770 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i771 ← pure (i769 ||| i770)
          let i772 ← pure (i768 &&& i771)
          let i773 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i774 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i775 ← pure (i773 &&& i774)
          let i776 ← pure (i772 ||| i775)
          let i777 ← pure (Zig.addWrap i767 i776)
          let _i778 ← Zig.store (α := BitVec 64) 8 i757 i777
          pure .br728) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br728 => (do
          match ← ((do
            let i781 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i782 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i783 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i784 ← Zig.callR (math_rotr__anon_73568ece3220 i783 (14 : BitVec 64))
            let i785 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i786 ← Zig.callR (math_rotr__anon_73568ece3220 i785 (18 : BitVec 64))
            let i787 ← pure (i784 ^^^ i786)
            let i788 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i789 ← Zig.callR (math_rotr__anon_73568ece3220 i788 (41 : BitVec 64))
            let i790 ← pure (i787 ^^^ i789)
            let i791 ← pure (Zig.addWrap i782 i790)
            let i792 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i793 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i794 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i795 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i796 ← pure (i794 ^^^ i795)
            let i797 ← pure (i793 &&& i796)
            let i798 ← pure (i792 ^^^ i797)
            let i799 ← pure (Zig.addWrap i791 i798)
            let i800 ← pure (Zig.addWrap i799 (8268148722764581231 : BitVec 64))
            let i801 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (12 : BitVec 64)))
            let i802 ← pure (Zig.addWrap i800 i801)
            let _i803 ← Zig.store (α := BitVec 64) 8 i781 i802
            let i804 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
            let i805 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i806 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i807 ← pure (Zig.addWrap i805 i806)
            let _i808 ← Zig.store (α := BitVec 64) 8 i804 i807
            let i809 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
            let i810 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i811 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i812 ← Zig.callR (math_rotr__anon_73568ece3220 i811 (28 : BitVec 64))
            let i813 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i814 ← Zig.callR (math_rotr__anon_73568ece3220 i813 (34 : BitVec 64))
            let i815 ← pure (i812 ^^^ i814)
            let i816 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i817 ← Zig.callR (math_rotr__anon_73568ece3220 i816 (39 : BitVec 64))
            let i818 ← pure (i815 ^^^ i817)
            let i819 ← pure (Zig.addWrap i810 i818)
            let i820 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i821 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i822 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i823 ← pure (i821 ||| i822)
            let i824 ← pure (i820 &&& i823)
            let i825 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i826 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i827 ← pure (i825 &&& i826)
            let i828 ← pure (i824 ||| i827)
            let i829 ← pure (Zig.addWrap i819 i828)
            let _i830 ← Zig.store (α := BitVec 64) 8 i809 i829
            pure .br780) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br780 => (do
            match ← ((do
              let i833 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i834 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i835 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i836 ← Zig.callR (math_rotr__anon_73568ece3220 i835 (14 : BitVec 64))
              let i837 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i838 ← Zig.callR (math_rotr__anon_73568ece3220 i837 (18 : BitVec 64))
              let i839 ← pure (i836 ^^^ i838)
              let i840 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i841 ← Zig.callR (math_rotr__anon_73568ece3220 i840 (41 : BitVec 64))
              let i842 ← pure (i839 ^^^ i841)
              let i843 ← pure (Zig.addWrap i834 i842)
              let i844 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i845 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i846 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i847 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i848 ← pure (i846 ^^^ i847)
              let i849 ← pure (i845 &&& i848)
              let i850 ← pure (i844 ^^^ i849)
              let i851 ← pure (Zig.addWrap i843 i850)
              let i852 ← pure (Zig.addWrap i851 (9286055187155687089 : BitVec 64))
              let i853 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (13 : BitVec 64)))
              let i854 ← pure (Zig.addWrap i852 i853)
              let _i855 ← Zig.store (α := BitVec 64) 8 i833 i854
              let i856 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
              let i857 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i858 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i859 ← pure (Zig.addWrap i857 i858)
              let _i860 ← Zig.store (α := BitVec 64) 8 i856 i859
              let i861 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
              let i862 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i863 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i864 ← Zig.callR (math_rotr__anon_73568ece3220 i863 (28 : BitVec 64))
              let i865 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i866 ← Zig.callR (math_rotr__anon_73568ece3220 i865 (34 : BitVec 64))
              let i867 ← pure (i864 ^^^ i866)
              let i868 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i869 ← Zig.callR (math_rotr__anon_73568ece3220 i868 (39 : BitVec 64))
              let i870 ← pure (i867 ^^^ i869)
              let i871 ← pure (Zig.addWrap i862 i870)
              let i872 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i873 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i874 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i875 ← pure (i873 ||| i874)
              let i876 ← pure (i872 &&& i875)
              let i877 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i878 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i879 ← pure (i877 &&& i878)
              let i880 ← pure (i876 ||| i879)
              let i881 ← pure (Zig.addWrap i871 i880)
              let _i882 ← Zig.store (α := BitVec 64) 8 i861 i881
              pure .br832) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br832 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part884 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part260 (p0 : Zig.Ptr) (i2 : Zig.Ptr) (i152 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit := do
  match ← ((do
    let i261 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i262 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i263 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i264 ← Zig.callR (math_rotr__anon_73568ece3220 i263 (14 : BitVec 64))
    let i265 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i266 ← Zig.callR (math_rotr__anon_73568ece3220 i265 (18 : BitVec 64))
    let i267 ← pure (i264 ^^^ i266)
    let i268 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i269 ← Zig.callR (math_rotr__anon_73568ece3220 i268 (41 : BitVec 64))
    let i270 ← pure (i267 ^^^ i269)
    let i271 ← pure (Zig.addWrap i262 i270)
    let i272 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i273 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
    let i274 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
    let i275 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
    let i276 ← pure (i274 ^^^ i275)
    let i277 ← pure (i273 &&& i276)
    let i278 ← pure (i272 ^^^ i277)
    let i279 ← pure (Zig.addWrap i271 i278)
    let i280 ← pure (Zig.addWrap i279 (13096744586834688815 : BitVec 64))
    let i281 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (2 : BitVec 64)))
    let i282 ← pure (Zig.addWrap i280 i281)
    let _i283 ← Zig.store (α := BitVec 64) 8 i261 i282
    let i284 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
    let i285 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
    let i286 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i287 ← pure (Zig.addWrap i285 i286)
    let _i288 ← Zig.store (α := BitVec 64) 8 i284 i287
    let i289 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
    let i290 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
    let i291 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i292 ← Zig.callR (math_rotr__anon_73568ece3220 i291 (28 : BitVec 64))
    let i293 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i294 ← Zig.callR (math_rotr__anon_73568ece3220 i293 (34 : BitVec 64))
    let i295 ← pure (i292 ^^^ i294)
    let i296 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i297 ← Zig.callR (math_rotr__anon_73568ece3220 i296 (39 : BitVec 64))
    let i298 ← pure (i295 ^^^ i297)
    let i299 ← pure (Zig.addWrap i290 i298)
    let i300 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
    let i301 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i302 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i303 ← pure (i301 ||| i302)
    let i304 ← pure (i300 &&& i303)
    let i305 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
    let i306 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
    let i307 ← pure (i305 &&& i306)
    let i308 ← pure (i304 ||| i307)
    let i309 ← pure (Zig.addWrap i299 i308)
    let _i310 ← Zig.store (α := BitVec 64) 8 i289 i309
    pure .br260) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
  | .br260 => (do
    match ← ((do
      let i313 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i314 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i315 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i316 ← Zig.callR (math_rotr__anon_73568ece3220 i315 (14 : BitVec 64))
      let i317 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i318 ← Zig.callR (math_rotr__anon_73568ece3220 i317 (18 : BitVec 64))
      let i319 ← pure (i316 ^^^ i318)
      let i320 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i321 ← Zig.callR (math_rotr__anon_73568ece3220 i320 (41 : BitVec 64))
      let i322 ← pure (i319 ^^^ i321)
      let i323 ← pure (Zig.addWrap i314 i322)
      let i324 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i325 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
      let i326 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
      let i327 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
      let i328 ← pure (i326 ^^^ i327)
      let i329 ← pure (i325 &&& i328)
      let i330 ← pure (i324 ^^^ i329)
      let i331 ← pure (Zig.addWrap i323 i330)
      let i332 ← pure (Zig.addWrap i331 (16840607885511220156 : BitVec 64))
      let i333 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (3 : BitVec 64)))
      let i334 ← pure (Zig.addWrap i332 i333)
      let _i335 ← Zig.store (α := BitVec 64) 8 i313 i334
      let i336 ← pure i152
      let i337 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
      let i338 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i339 ← pure (Zig.addWrap i337 i338)
      let _i340 ← Zig.store (α := BitVec 64) 8 i336 i339
      let i341 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
      let i342 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
      let i343 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i344 ← Zig.callR (math_rotr__anon_73568ece3220 i343 (28 : BitVec 64))
      let i345 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i346 ← Zig.callR (math_rotr__anon_73568ece3220 i345 (34 : BitVec 64))
      let i347 ← pure (i344 ^^^ i346)
      let i348 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i349 ← Zig.callR (math_rotr__anon_73568ece3220 i348 (39 : BitVec 64))
      let i350 ← pure (i347 ^^^ i349)
      let i351 ← pure (Zig.addWrap i342 i350)
      let i352 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
      let i353 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i354 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i355 ← pure (i353 ||| i354)
      let i356 ← pure (i352 &&& i355)
      let i357 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
      let i358 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
      let i359 ← pure (i357 &&& i358)
      let i360 ← pure (i356 ||| i359)
      let i361 ← pure (Zig.addWrap i351 i360)
      let _i362 ← Zig.store (α := BitVec 64) 8 i341 i361
      pure .br312) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br312 => (do
      match ← ((do
        let i365 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i366 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i367 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i368 ← Zig.callR (math_rotr__anon_73568ece3220 i367 (14 : BitVec 64))
        let i369 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i370 ← Zig.callR (math_rotr__anon_73568ece3220 i369 (18 : BitVec 64))
        let i371 ← pure (i368 ^^^ i370)
        let i372 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i373 ← Zig.callR (math_rotr__anon_73568ece3220 i372 (41 : BitVec 64))
        let i374 ← pure (i371 ^^^ i373)
        let i375 ← pure (Zig.addWrap i366 i374)
        let i376 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i377 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
        let i378 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
        let i379 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
        let i380 ← pure (i378 ^^^ i379)
        let i381 ← pure (i377 &&& i380)
        let i382 ← pure (i376 ^^^ i381)
        let i383 ← pure (Zig.addWrap i375 i382)
        let i384 ← pure (Zig.addWrap i383 (4131703408338449720 : BitVec 64))
        let i385 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (4 : BitVec 64)))
        let i386 ← pure (Zig.addWrap i384 i385)
        let _i387 ← Zig.store (α := BitVec 64) 8 i365 i386
        let i388 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
        let i389 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
        let i390 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i391 ← pure (Zig.addWrap i389 i390)
        let _i392 ← Zig.store (α := BitVec 64) 8 i388 i391
        let i393 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
        let i394 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
        let i395 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i396 ← Zig.callR (math_rotr__anon_73568ece3220 i395 (28 : BitVec 64))
        let i397 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i398 ← Zig.callR (math_rotr__anon_73568ece3220 i397 (34 : BitVec 64))
        let i399 ← pure (i396 ^^^ i398)
        let i400 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i401 ← Zig.callR (math_rotr__anon_73568ece3220 i400 (39 : BitVec 64))
        let i402 ← pure (i399 ^^^ i401)
        let i403 ← pure (Zig.addWrap i394 i402)
        let i404 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
        let i405 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i406 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i407 ← pure (i405 ||| i406)
        let i408 ← pure (i404 &&& i407)
        let i409 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
        let i410 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
        let i411 ← pure (i409 &&& i410)
        let i412 ← pure (i408 ||| i411)
        let i413 ← pure (Zig.addWrap i403 i412)
        let _i414 ← Zig.store (α := BitVec 64) 8 i393 i413
        pure .br364) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br364 => (do
        match ← ((do
          let i417 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i418 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i419 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i420 ← Zig.callR (math_rotr__anon_73568ece3220 i419 (14 : BitVec 64))
          let i421 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i422 ← Zig.callR (math_rotr__anon_73568ece3220 i421 (18 : BitVec 64))
          let i423 ← pure (i420 ^^^ i422)
          let i424 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i425 ← Zig.callR (math_rotr__anon_73568ece3220 i424 (41 : BitVec 64))
          let i426 ← pure (i423 ^^^ i425)
          let i427 ← pure (Zig.addWrap i418 i426)
          let i428 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i429 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i430 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i431 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i432 ← pure (i430 ^^^ i431)
          let i433 ← pure (i429 &&& i432)
          let i434 ← pure (i428 ^^^ i433)
          let i435 ← pure (Zig.addWrap i427 i434)
          let i436 ← pure (Zig.addWrap i435 (6480981068601479193 : BitVec 64))
          let i437 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (5 : BitVec 64)))
          let i438 ← pure (Zig.addWrap i436 i437)
          let _i439 ← Zig.store (α := BitVec 64) 8 i417 i438
          let i440 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
          let i441 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i442 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i443 ← pure (Zig.addWrap i441 i442)
          let _i444 ← Zig.store (α := BitVec 64) 8 i440 i443
          let i445 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
          let i446 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i447 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i448 ← Zig.callR (math_rotr__anon_73568ece3220 i447 (28 : BitVec 64))
          let i449 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i450 ← Zig.callR (math_rotr__anon_73568ece3220 i449 (34 : BitVec 64))
          let i451 ← pure (i448 ^^^ i450)
          let i452 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i453 ← Zig.callR (math_rotr__anon_73568ece3220 i452 (39 : BitVec 64))
          let i454 ← pure (i451 ^^^ i453)
          let i455 ← pure (Zig.addWrap i446 i454)
          let i456 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i457 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i458 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i459 ← pure (i457 ||| i458)
          let i460 ← pure (i456 &&& i459)
          let i461 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i462 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i463 ← pure (i461 &&& i462)
          let i464 ← pure (i460 ||| i463)
          let i465 ← pure (Zig.addWrap i455 i464)
          let _i466 ← Zig.store (α := BitVec 64) 8 i445 i465
          pure .br416) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br416 => (do
          match ← ((do
            let i469 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i470 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i471 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i472 ← Zig.callR (math_rotr__anon_73568ece3220 i471 (14 : BitVec 64))
            let i473 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i474 ← Zig.callR (math_rotr__anon_73568ece3220 i473 (18 : BitVec 64))
            let i475 ← pure (i472 ^^^ i474)
            let i476 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i477 ← Zig.callR (math_rotr__anon_73568ece3220 i476 (41 : BitVec 64))
            let i478 ← pure (i475 ^^^ i477)
            let i479 ← pure (Zig.addWrap i470 i478)
            let i480 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i481 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i482 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i483 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i484 ← pure (i482 ^^^ i483)
            let i485 ← pure (i481 &&& i484)
            let i486 ← pure (i480 ^^^ i485)
            let i487 ← pure (Zig.addWrap i479 i486)
            let i488 ← pure (Zig.addWrap i487 (10538285296894168987 : BitVec 64))
            let i489 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (6 : BitVec 64)))
            let i490 ← pure (Zig.addWrap i488 i489)
            let _i491 ← Zig.store (α := BitVec 64) 8 i469 i490
            let i492 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (5 : BitVec 64)))
            let i493 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i494 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i495 ← pure (Zig.addWrap i493 i494)
            let _i496 ← Zig.store (α := BitVec 64) 8 i492 i495
            let i497 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (1 : BitVec 64)))
            let i498 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i499 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i500 ← Zig.callR (math_rotr__anon_73568ece3220 i499 (28 : BitVec 64))
            let i501 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i502 ← Zig.callR (math_rotr__anon_73568ece3220 i501 (34 : BitVec 64))
            let i503 ← pure (i500 ^^^ i502)
            let i504 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i505 ← Zig.callR (math_rotr__anon_73568ece3220 i504 (39 : BitVec 64))
            let i506 ← pure (i503 ^^^ i505)
            let i507 ← pure (Zig.addWrap i498 i506)
            let i508 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i509 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i510 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i511 ← pure (i509 ||| i510)
            let i512 ← pure (i508 &&& i511)
            let i513 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i514 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i515 ← pure (i513 &&& i514)
            let i516 ← pure (i512 ||| i515)
            let i517 ← pure (Zig.addWrap i507 i516)
            let _i518 ← Zig.store (α := BitVec 64) 8 i497 i517
            pure .br468) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br468 => (do
            match ← ((do
              let i521 ← pure i152
              let i522 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i523 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i524 ← Zig.callR (math_rotr__anon_73568ece3220 i523 (14 : BitVec 64))
              let i525 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i526 ← Zig.callR (math_rotr__anon_73568ece3220 i525 (18 : BitVec 64))
              let i527 ← pure (i524 ^^^ i526)
              let i528 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i529 ← Zig.callR (math_rotr__anon_73568ece3220 i528 (41 : BitVec 64))
              let i530 ← pure (i527 ^^^ i529)
              let i531 ← pure (Zig.addWrap i522 i530)
              let i532 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i533 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
              let i534 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
              let i535 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
              let i536 ← pure (i534 ^^^ i535)
              let i537 ← pure (i533 &&& i536)
              let i538 ← pure (i532 ^^^ i537)
              let i539 ← pure (Zig.addWrap i531 i538)
              let i540 ← pure (Zig.addWrap i539 (12329834152419229976 : BitVec 64))
              let i541 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (7 : BitVec 64)))
              let i542 ← pure (Zig.addWrap i540 i541)
              let _i543 ← Zig.store (α := BitVec 64) 8 i521 i542
              let i544 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (4 : BitVec 64)))
              let i545 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
              let i546 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i547 ← pure (Zig.addWrap i545 i546)
              let _i548 ← Zig.store (α := BitVec 64) 8 i544 i547
              let i549 ← pure i152
              let i550 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
              let i551 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i552 ← Zig.callR (math_rotr__anon_73568ece3220 i551 (28 : BitVec 64))
              let i553 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i554 ← Zig.callR (math_rotr__anon_73568ece3220 i553 (34 : BitVec 64))
              let i555 ← pure (i552 ^^^ i554)
              let i556 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i557 ← Zig.callR (math_rotr__anon_73568ece3220 i556 (39 : BitVec 64))
              let i558 ← pure (i555 ^^^ i557)
              let i559 ← pure (Zig.addWrap i550 i558)
              let i560 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
              let i561 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i562 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i563 ← pure (i561 ||| i562)
              let i564 ← pure (i560 &&& i563)
              let i565 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
              let i566 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
              let i567 ← pure (i565 &&& i566)
              let i568 ← pure (i564 ||| i567)
              let i569 ← pure (Zig.addWrap i559 i568)
              let _i570 ← Zig.store (α := BitVec 64) 8 i549 i569
              pure .br520) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
            | .br520 => (do
              crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part572 p0 i2 i152)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let s2 ← Zig.allocStack 640 8
  let s152 ← Zig.allocStack 64 8
  let e ← ((do
    let i2 ← pure (← get).s
    let _i3 ← Zig.storeUndef (Vector (BitVec 64) 80) 8 i2
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7 p1 i2) crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.again7) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
    | .br6 => (do
      match ← ((do
        Zig.loop (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46 i2) crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.again46) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
      | .br45 => (do
        let i152 ← pure (← get).v
        let i153 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
        let i154 ← Zig.load (Vector (BitVec 64) 8) 8 i153
        let _i155 ← Zig.store (α := Vector (BitVec 64) 8) 8 i152 i154
        match ← ((do
          let i157 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
          let i158 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i159 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i160 ← Zig.callR (math_rotr__anon_73568ece3220 i159 (14 : BitVec 64))
          let i161 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i162 ← Zig.callR (math_rotr__anon_73568ece3220 i161 (18 : BitVec 64))
          let i163 ← pure (i160 ^^^ i162)
          let i164 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i165 ← Zig.callR (math_rotr__anon_73568ece3220 i164 (41 : BitVec 64))
          let i166 ← pure (i163 ^^^ i165)
          let i167 ← pure (Zig.addWrap i158 i166)
          let i168 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i169 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
          let i170 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
          let i171 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
          let i172 ← pure (i170 ^^^ i171)
          let i173 ← pure (i169 &&& i172)
          let i174 ← pure (i168 ^^^ i173)
          let i175 ← pure (Zig.addWrap i167 i174)
          let i176 ← pure (Zig.addWrap i175 (4794697086780616226 : BitVec 64))
          let i177 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (0 : BitVec 64)))
          let i178 ← pure (Zig.addWrap i176 i177)
          let _i179 ← Zig.store (α := BitVec 64) 8 i157 i178
          let i180 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (3 : BitVec 64)))
          let i181 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
          let i182 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i183 ← pure (Zig.addWrap i181 i182)
          let _i184 ← Zig.store (α := BitVec 64) 8 i180 i183
          let i185 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (7 : BitVec 64)))
          let i186 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
          let i187 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i188 ← Zig.callR (math_rotr__anon_73568ece3220 i187 (28 : BitVec 64))
          let i189 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i190 ← Zig.callR (math_rotr__anon_73568ece3220 i189 (34 : BitVec 64))
          let i191 ← pure (i188 ^^^ i190)
          let i192 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i193 ← Zig.callR (math_rotr__anon_73568ece3220 i192 (39 : BitVec 64))
          let i194 ← pure (i191 ^^^ i193)
          let i195 ← pure (Zig.addWrap i186 i194)
          let i196 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
          let i197 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i198 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i199 ← pure (i197 ||| i198)
          let i200 ← pure (i196 &&& i199)
          let i201 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
          let i202 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
          let i203 ← pure (i201 &&& i202)
          let i204 ← pure (i200 ||| i203)
          let i205 ← pure (Zig.addWrap i195 i204)
          let _i206 ← Zig.store (α := BitVec 64) 8 i185 i205
          pure .br156) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
        | .br156 => (do
          match ← ((do
            let i209 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
            let i210 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i211 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i212 ← Zig.callR (math_rotr__anon_73568ece3220 i211 (14 : BitVec 64))
            let i213 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i214 ← Zig.callR (math_rotr__anon_73568ece3220 i213 (18 : BitVec 64))
            let i215 ← pure (i212 ^^^ i214)
            let i216 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i217 ← Zig.callR (math_rotr__anon_73568ece3220 i216 (41 : BitVec 64))
            let i218 ← pure (i215 ^^^ i217)
            let i219 ← pure (Zig.addWrap i210 i218)
            let i220 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i221 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (3 : BitVec 64)))
            let i222 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (4 : BitVec 64)))
            let i223 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (5 : BitVec 64)))
            let i224 ← pure (i222 ^^^ i223)
            let i225 ← pure (i221 &&& i224)
            let i226 ← pure (i220 ^^^ i225)
            let i227 ← pure (Zig.addWrap i219 i226)
            let i228 ← pure (Zig.addWrap i227 (8158064640168781261 : BitVec 64))
            let i229 ← Zig.callM (Zig.load (BitVec 64) 8 (i2.elem 8 (1 : BitVec 64)))
            let i230 ← pure (Zig.addWrap i228 i229)
            let _i231 ← Zig.store (α := BitVec 64) 8 i209 i230
            let i232 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (2 : BitVec 64)))
            let i233 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (2 : BitVec 64)))
            let i234 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i235 ← pure (Zig.addWrap i233 i234)
            let _i236 ← Zig.store (α := BitVec 64) 8 i232 i235
            let i237 ← Zig.callM (Zig.ptrProject i152 (·.elem 8 (6 : BitVec 64)))
            let i238 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (6 : BitVec 64)))
            let i239 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i240 ← Zig.callR (math_rotr__anon_73568ece3220 i239 (28 : BitVec 64))
            let i241 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i242 ← Zig.callR (math_rotr__anon_73568ece3220 i241 (34 : BitVec 64))
            let i243 ← pure (i240 ^^^ i242)
            let i244 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i245 ← Zig.callR (math_rotr__anon_73568ece3220 i244 (39 : BitVec 64))
            let i246 ← pure (i243 ^^^ i245)
            let i247 ← pure (Zig.addWrap i238 i246)
            let i248 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (7 : BitVec 64)))
            let i249 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i250 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i251 ← pure (i249 ||| i250)
            let i252 ← pure (i248 &&& i251)
            let i253 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (0 : BitVec 64)))
            let i254 ← Zig.callM (Zig.load (BitVec 64) 8 (i152.elem 8 (1 : BitVec 64)))
            let i255 ← pure (i253 &&& i254)
            let i256 ← pure (i252 ||| i255)
            let i257 ← pure (Zig.addWrap i247 i256)
            let _i258 ← Zig.store (α := BitVec 64) 8 i237 i257
            pure .br208) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit) with
          | .br208 => (do
            crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part260 p0 i2 i152)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundExit).run' { (default : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_roundLocals) with s := s2, v := s152 }
  Zig.free s152
  Zig.free s2
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop4321 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop46 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.loop7 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part4004 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3692 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3380 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part3068 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2756 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2444 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part2132 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1820 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1508 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part1196 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part884 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part572 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round.part260 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round

structure crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals where
  i : BitVec 64
  len : BitVec 128
  local114 : BitVec 64
  deriving Inhabited

inductive crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit where
  | ret
  | br9
  | br16
  | br29
  | br40
  | br85
  | br76
  | br74
  | br130
  | br135
  | br119
  | br116
  | rep75
  | rep117

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.again117 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit → Bool
  | .rep117 => true
  | _ => false

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.again75 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit → Bool
  | .rep75 => true
  | _ => false

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop117 (p1 : Zig.Ptr) (i113 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit := do
  Zig.callM Zig.tick
  let i118 ← pure ((← get).local114)
  match ← ((do
    let i120 ← pure (i118)
    let i121 ← pure (Zig.lt false i120 (8 : BitVec 64))
    if i121 then (do
      let i123 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i118 >>= fun _ => Zig.load (BitVec 64) 8 (i113.elem 8 i118))
      let i124 ← Zig.mul false (8 : BitVec 64) i118
      let i125 ← pure (p1)
      let i126 ← Zig.callM (Zig.ptrProject i125 (·.elem 1 i124))
      let i127 ← Zig.add false i124 (8 : BitVec 64) (safe := false)
      let i128 ← pure (i126)
      let i129 ← pure (Zig.le false i127 (64 : BitVec 64))
      match ← ((do
        if i129 then (do
          pure .br130)
        else (do
          throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals 133 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
      | .br130 => (do
        match ← ((do
          let i136 ← pure (Zig.byteSwap i123)
          let i137 ← (pure (Zig.BitCast.toLanes (n := 8) (w := 8) (i136)) : Zig.Result (Vector (BitVec 8) 8))
          let _i138 ← Zig.store (α := Vector (BitVec 8) 8) 1 i128 i137
          pure .br135) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
        | .br135 => (do
          pure .br119)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br116)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
  | .br119 => (do
    let i142 ← Zig.add false i118 (1 : BitVec 64) (safe := false)
    let _i143 ← modify (fun s => { s with local114 := i142 })
    pure .rep117)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop75 (p0 : Zig.Ptr) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i77 ← pure ((← get).i)
    let i78 ← pure (i77)
    let i79 ← pure (Zig.lt false i78 (16 : BitVec 64))
    if i79 then (do
      let i81 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
      let i82 ← pure ((← get).i)
      let i83 ← Zig.sub false (127 : BitVec 64) i82
      let i84 ← pure (Zig.lt false i83 (128 : BitVec 64))
      match ← ((do
        if i84 then (do
          pure .br85)
        else (do
          throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals 88 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
      | .br85 => (do
        let i90 ← Zig.callM (Zig.checkIndex (128 : BitVec 64) i83) >>= fun _ => Zig.callM (Zig.ptrProject i81 (·.elem 1 i83))
        let i91 ← pure ((← get).len)
        let i92 ← pure (i91 &&& (255 : BitVec 128))
        let i93 ← Zig.intCast false false 8 i92
        let _i94 ← Zig.store (α := BitVec 8) 1 i90 i93
        let i95 ← pure ((← get).len)
        let i96 ← pure (Zig.shr false i95 (8 : BitVec 7))
        let _i97 ← modify (fun s => { s with len := i96 })
        let i98 ← pure ((← get).i)
        let i99 ← Zig.add false i98 (1 : BitVec 64)
        let _i100 ← modify (fun s => { s with i := i99 })
        pure .br76)
      | e => pure e)
    else (do
      pure .br74)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
  | .br76 => (do
    pure .rep75)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
    let i3 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
    let i4 ← Zig.load (BitVec 8) 1 i3
    let i5 ← pure (i2)
    let i6 ← Zig.intCast false false 64 i4 (safe := false)
    let i7 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 i6))
    let i8 ← pure (Zig.le false i6 (128 : BitVec 64))
    match ← ((do
      if i8 then (do
        pure .br9)
      else (do
        throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals 12 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
    | .br9 => (do
      let i14 ← Zig.sub false (128 : BitVec 64) i6 (safe := false)
      let i15 ← pure (Zig.le false (128 : BitVec 64) (128 : BitVec 64))
      match ← ((do
        if i15 then (do
          pure .br16)
        else (do
          throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals 19 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
      | .br16 => (do
        let i21 ← Zig.callM (Zig.checkSliceEnd (128 : BitVec 64) i6 i14 0 >>= fun _ => pure (⟨i7, i14⟩ : Zig.Slice))
        let _i22 ← pure i21.len
        let _i23 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i21.ptr i21.len (some (0 : BitVec 8)))
        let i24 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
        let i25 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
        let i26 ← Zig.load (BitVec 8) 1 i25
        let i27 ← Zig.intCast false false 64 i26 (safe := false)
        let i28 ← pure (Zig.lt false i27 (128 : BitVec 64))
        match ← ((do
          if i28 then (do
            pure .br29)
          else (do
            throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals 32 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
        | .br29 => (do
          let i34 ← Zig.callM (Zig.checkIndex (128 : BitVec 64) i27) >>= fun _ => Zig.callM (Zig.ptrProject i24 (·.elem 1 i27))
          let _i35 ← Zig.store (α := BitVec 8) 1 i34 (128 : BitVec 8)
          let i36 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
          let i37 ← Zig.load (BitVec 8) 1 i36
          let i38 ← Zig.add false i37 (1 : BitVec 8)
          let _i39 ← Zig.store (α := BitVec 8) 1 i36 i38
          match ← ((do
            let i41 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
            let i42 ← Zig.load (BitVec 8) 1 i41
            let i43 ← Zig.sub false (128 : BitVec 8) i42
            let i44 ← pure (Zig.lt false i43 (16 : BitVec 8))
            if i44 then (do
              let i46 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
              let i47 ← pure (i46)
              let i48 ← pure i47
              let i49 ← pure (i48)
              let i50 ← pure (i49)
              let _i51 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round p0 i50)
              let i52 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
              let i53 ← pure (i52)
              let i54 ← pure i53
              let i55 ← pure (i54)
              let _i56 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i55 (128 : BitVec 64) (some (0 : BitVec 8)))
              pure .br40)
            else (do
              pure .br40)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
          | .br40 => (do
            let _i60 ← modify (fun s => { s with i := (1 : BitVec 64) })
            let i62 ← pure p0
            let i63 ← Zig.load (BitVec 128) 16 i62
            let i64 ← pure (Zig.shr false i63 (5 : BitVec 7))
            let _i65 ← modify (fun s => { s with len := i64 })
            let i66 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
            let i67 ← Zig.callM (Zig.ptrProject i66 (·.elem 1 (127 : BitVec 64)))
            let i68 ← pure p0
            let i69 ← Zig.load (BitVec 128) 16 i68
            let i70 ← pure (i69 &&& (31 : BitVec 128))
            let i71 ← Zig.intCast false false 8 i70
            let i72 ← pure (Zig.shl i71 (3 : BitVec 3))
            let _i73 ← Zig.store (α := BitVec 8) 1 i67 i72
            match ← ((do
              Zig.loop (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop75 p0) crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.again75) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
            | .br74 => (do
              let i104 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
              let i105 ← pure (i104)
              let i106 ← pure i105
              let i107 ← pure (i106)
              let i108 ← pure (i107)
              let _i109 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round p0 i108)
              let i110 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
              let i111 ← pure (i110)
              let i112 ← pure i111
              let i113 ← pure (i112)
              let _i115 ← modify (fun s => { s with local114 := (0 : BitVec 64) })
              match ← ((do
                Zig.loop (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop117 p1 i113) crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.again117) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit) with
              | .br116 => (do
                pure .ret)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalExit).run' (default : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_finalLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop117 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final.loop75 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final

structure crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_initLocals where
  deriving Inhabited

inductive crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_initExit where
  | ret (v : Zig.Bytes (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512))

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_init (p0 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_Options) : Zig.Result (Zig.Bytes (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512)) := do
  let e ← ((do
    pure (.ret (Zig.writeBytes ((Zig.Enc.encode (({ s := (#v[(7640891576956012808 : BitVec 64), (13503953896175478587 : BitVec 64), (4354685564936845355 : BitVec 64), (11912009170470909681 : BitVec 64), (5840696475078001361 : BitVec 64), (11170449401992604703 : BitVec 64), (2270897969802886507 : BitVec 64), (6620516959819538809 : BitVec 64)] : Vector (BitVec 64) 8), buf := default, buf_len := (0 : BitVec 8), total_len := (0 : BitVec 128) } : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512) : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512))) 80 (Array.replicate 128 .undef)))) : Zig.M crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_initLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_initExit).run' (default : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_init

structure crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals where
  off : BitVec 64
  deriving Inhabited

inductive crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit where
  | ret
  | br8 (v : Bool)
  | br36
  | br48
  | br57
  | br69
  | br4
  | br99
  | br84
  | br82
  | br116
  | br124
  | br139
  | br148
  | br160
  | br173
  | br181
  | rep83

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.again83 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit → Bool
  | .rep83 => true
  | _ => false

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.loop83 (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i85 ← pure ((← get).off)
    let i86 ← Zig.add false i85 (128 : BitVec 64)
    let i87 ← pure p1.len
    let i88 ← pure (i86)
    let i89 ← pure (i87)
    let i90 ← pure (Zig.le false i88 i89)
    if i90 then (do
      let i92 ← pure ((← get).off)
      let i93 ← pure p1.ptr
      let i94 ← Zig.callM (Zig.ptrProject i93 (·.elem 1 i92))
      let i95 ← Zig.add false i92 (128 : BitVec 64) (safe := false)
      let i96 ← pure (i94)
      let i97 ← pure p1.len
      let i98 ← pure (Zig.le false i95 i97)
      match ← ((do
        if i98 then (do
          pure .br99)
        else (do
          throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 102 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
      | .br99 => (do
        let _i104 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round p0 i96)
        let i105 ← pure ((← get).off)
        let i106 ← Zig.add false i105 (128 : BitVec 64)
        let _i107 ← modify (fun s => { s with off := i106 })
        pure .br84)
      | e => pure e)
    else (do
      pure .br82)) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
  | .br84 => (do
    pure .rep83)
  | e => pure e

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with off := (0 : BitVec 64) })
    match ← ((do
      let i5 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
      let i6 ← Zig.load (BitVec 8) 1 i5
      let i7 ← pure (i6 != (0 : BitVec 8))
      match ← ((do
        if i7 then (do
          let i10 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
          let i11 ← Zig.load (BitVec 8) 1 i10
          let i12 ← pure p1.len
          let i13 ← Zig.intCast false false 64 i11 (safe := false)
          let i14 ← Zig.add false i13 i12
          let i15 ← pure (i14)
          let i16 ← pure (Zig.ge false i15 (128 : BitVec 64))
          pure (.br8 i16))
        else (do
          pure (.br8 false))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
      | .br8 v8 => (do
        if v8 then (do
          let i20 ← pure ((← get).off)
          let i21 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
          let i22 ← Zig.load (BitVec 8) 1 i21
          let i23 ← Zig.sub false (128 : BitVec 8) i22
          let i24 ← Zig.intCast false false 64 i23 (safe := false)
          let i25 ← Zig.add false i20 i24
          let _i26 ← modify (fun s => { s with off := i25 })
          let i27 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
          let i28 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
          let i29 ← Zig.load (BitVec 8) 1 i28
          let i30 ← pure ((← get).off)
          let i31 ← pure (i27)
          let i32 ← Zig.intCast false false 64 i29 (safe := false)
          let i33 ← Zig.callM (Zig.ptrProject i31 (·.elem 1 i32))
          let i34 ← Zig.add false i32 i30 (safe := false)
          let i35 ← pure (Zig.le false i34 (128 : BitVec 64))
          match ← ((do
            if i35 then (do
              pure .br36)
            else (do
              throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 39 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
          | .br36 => (do
            let i41 ← Zig.callM (Zig.checkSliceEnd (128 : BitVec 64) i32 i30 0 >>= fun _ => pure (⟨i33, i30⟩ : Zig.Slice))
            let i42 ← pure ((← get).off)
            let i43 ← pure p1.ptr
            let i44 ← pure i43
            let i45 ← Zig.sub false i42 (0 : BitVec 64) (safe := false)
            let i46 ← pure p1.len
            let i47 ← pure (Zig.le false i42 i46)
            match ← ((do
              if i47 then (do
                pure .br48)
              else (do
                throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 51 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
            | .br48 => (do
              let i53 ← Zig.callM (Zig.checkSliceEnd p1.len (0 : BitVec 64) i45 0 >>= fun _ => pure (⟨i44, i45⟩ : Zig.Slice))
              let i54 ← pure i41.len
              let i55 ← pure i53.len
              let i56 ← pure (i54 == i55)
              match ← ((do
                if i56 then (do
                  pure .br57)
                else (do
                  throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 60 .panic))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
              | .br57 => (do
                let i62 ← pure i53.ptr
                let i63 ← pure i41.ptr
                let i64 ← Zig.callM (Zig.ptrProject i62 (·.elem 1 i54))
                let i65 ← Zig.callM (Zig.ptrProject i63 (·.elem 1 i54))
                let i66 ← Zig.callM (Zig.ptrLe i64 i63)
                let i67 ← Zig.callM (Zig.ptrLe i65 i62)
                let i68 ← pure (i66 || i67)
                match ← ((do
                  if i68 then (do
                    pure .br69)
                  else (do
                    throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 72 .panic))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
                | .br69 => (do
                  let _i74 ← Zig.callM (Zig.memcpy 1 1 1 i41.ptr i62 i41.len i53.len)
                  let i75 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
                  let i76 ← pure (i75)
                  let _i77 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_round p0 i76)
                  let i78 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
                  let _i79 ← Zig.store (α := BitVec 8) 1 i78 (0 : BitVec 8)
                  pure .br4)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        else (do
          pure .br4))
      | e => pure e) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
    | .br4 => (do
      match ← ((do
        Zig.loop (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.loop83 p0 p1) crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.again83) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
      | .br82 => (do
        let i111 ← pure ((← get).off)
        let i112 ← pure p1.ptr
        let i113 ← Zig.callM (Zig.ptrProject i112 (·.elem 1 i111))
        let i114 ← pure p1.len
        let i115 ← pure (Zig.le false i111 i114)
        match ← ((do
          if i115 then (do
            pure .br116)
          else (do
            throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 119 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
        | .br116 => (do
          let i121 ← Zig.sub false i114 i111 (safe := false)
          let i122 ← pure p1.len
          let i123 ← pure (Zig.le false i114 i122)
          match ← ((do
            if i123 then (do
              pure .br124)
            else (do
              throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 127 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
          | .br124 => (do
            let i129 ← Zig.callM (Zig.checkSliceEnd p1.len i111 i121 0 >>= fun _ => pure (⟨i113, i121⟩ : Zig.Slice))
            let i130 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
            let i131 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
            let i132 ← Zig.load (BitVec 8) 1 i131
            let i133 ← pure i129.len
            let i134 ← pure (i130)
            let i135 ← Zig.intCast false false 64 i132 (safe := false)
            let i136 ← Zig.callM (Zig.ptrProject i134 (·.elem 1 i135))
            let i137 ← Zig.add false i135 i133 (safe := false)
            let i138 ← pure (Zig.le false i137 (128 : BitVec 64))
            match ← ((do
              if i138 then (do
                pure .br139)
              else (do
                throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 142 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
            | .br139 => (do
              let i144 ← Zig.callM (Zig.checkSliceEnd (128 : BitVec 64) i135 i133 0 >>= fun _ => pure (⟨i136, i133⟩ : Zig.Slice))
              let i145 ← pure i144.len
              let i146 ← pure i129.len
              let i147 ← pure (i145 == i146)
              match ← ((do
                if i147 then (do
                  pure .br148)
                else (do
                  throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 151 .panic))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
              | .br148 => (do
                let i153 ← pure i129.ptr
                let i154 ← pure i144.ptr
                let i155 ← Zig.callM (Zig.ptrProject i153 (·.elem 1 i145))
                let i156 ← Zig.callM (Zig.ptrProject i154 (·.elem 1 i145))
                let i157 ← Zig.callM (Zig.ptrLe i155 i154)
                let i158 ← Zig.callM (Zig.ptrLe i156 i153)
                let i159 ← pure (i157 || i158)
                match ← ((do
                  if i159 then (do
                    pure .br160)
                  else (do
                    throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 163 .panic))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
                | .br160 => (do
                  let _i165 ← Zig.callM (Zig.memcpy 1 1 1 i144.ptr i153 i144.len i129.len)
                  let i166 ← Zig.callM (Zig.ptrProject p0 (·.add 208))
                  let i167 ← Zig.load (BitVec 8) 1 i166
                  let i168 ← pure ((← get).off)
                  let i169 ← pure p1.ptr
                  let i170 ← Zig.callM (Zig.ptrProject i169 (·.elem 1 i168))
                  let i171 ← pure p1.len
                  let i172 ← pure (Zig.le false i168 i171)
                  match ← ((do
                    if i172 then (do
                      pure .br173)
                    else (do
                      throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 176 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
                  | .br173 => (do
                    let i178 ← Zig.sub false i171 i168 (safe := false)
                    let i179 ← pure p1.len
                    let i180 ← pure (Zig.le false i171 i179)
                    match ← ((do
                      if i180 then (do
                        pure .br181)
                      else (do
                        throw (.site crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals 184 .outOfBounds))) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit) with
                    | .br181 => (do
                      let i186 ← Zig.callM (Zig.checkSliceEnd p1.len i168 i178 0 >>= fun _ => pure (⟨i170, i178⟩ : Zig.Slice))
                      let i187 ← pure i186.len
                      let i188 ← Zig.intCast false false 8 i187
                      let i189 ← Zig.add false i167 i188
                      let _i190 ← Zig.store (α := BitVec 8) 1 i166 i189
                      let i191 ← pure p0
                      let i192 ← Zig.load (BitVec 128) 16 i191
                      let i193 ← pure p1.len
                      let i194 ← Zig.intCast false false 128 i193 (safe := false)
                      let i195 ← Zig.add false i192 i194
                      let _i196 ← Zig.store (α := BitVec 128) 16 i191 i195
                      pure .ret)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateExit).run' (default : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_updateLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update.loop83 crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update

structure crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hashLocals where
  d : Zig.Ptr
  deriving Inhabited

inductive crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hashExit where
  | ret

def crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hash (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_Options) : Zig.MemM (Unit) := do
  let s2 ← Zig.allocStack 224 16
  let e ← ((do
    let i2 ← pure (← get).d
    let i3 ← Zig.callR (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_init ({  } : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_Options))
    let _i4 ← Zig.storeBytes i2 16 i3
    let _i5 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update i2 p0)
    let _i6 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final i2 p1)
    pure .ret) : Zig.MM crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hashLocals crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hashExit).run' { (default : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hashLocals) with d := s2 }
  Zig.free s2
  match e with
  | .ret => pure ()

attribute [zig_run] crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hash

structure sha256FinalLocals where
  deriving Inhabited

inductive sha256FinalExit where
  | ret

def sha256Final (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_final p0 p1)
    pure .ret) : Zig.MM sha256FinalLocals sha256FinalExit).run' (default : sha256FinalLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] sha256Final

structure sha256HashLocals where
  deriving Inhabited

inductive sha256HashExit where
  | ret

def sha256Hash (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i6 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_hash i5 p2 ({  } : crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_Options))
    pure .ret) : Zig.MM sha256HashLocals sha256HashExit).run' (default : sha256HashLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] sha256Hash

structure sha256UpdateLocals where
  deriving Inhabited

inductive sha256UpdateExit where
  | ret

def sha256Update (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i6 ← Zig.callM (crypto_sha2_Sha2x32____1779033703__3144134277__1013904242__2773480762__1359893119__2600822924__528734635__1541459225___256_update p0 i5)
    pure .ret) : Zig.MM sha256UpdateLocals sha256UpdateExit).run' (default : sha256UpdateLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] sha256Update

structure sha512FinalLocals where
  deriving Inhabited

inductive sha512FinalExit where
  | ret

def sha512Final (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_final p0 p1)
    pure .ret) : Zig.MM sha512FinalLocals sha512FinalExit).run' (default : sha512FinalLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] sha512Final

structure sha512HashLocals where
  deriving Inhabited

inductive sha512HashExit where
  | ret

def sha512Hash (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i6 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_hash i5 p2 ({  } : crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_Options))
    pure .ret) : Zig.MM sha512HashLocals sha512HashExit).run' (default : sha512HashLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] sha512Hash

structure sha512UpdateLocals where
  deriving Inhabited

inductive sha512UpdateExit where
  | ret

def sha512Update (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p1
    let i4 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i5 ← pure (⟨i3, i4⟩ : Zig.Slice)
    let _i6 ← Zig.callM (crypto_sha2_Sha2x64____7640891576956012808__13503953896175478587__4354685564936845355__11912009170470909681__5840696475078001361__11170449401992604703__2270897969802886507__6620516959819538809___512_update p0 i5)
    pure .ret) : Zig.MM sha512UpdateLocals sha512UpdateExit).run' (default : sha512UpdateLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] sha512Update

end StdSha2