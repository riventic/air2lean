-- air2lean-profile: {"correspondence":"model","float_semantics":"compiler-rt","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"apple_m1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["aes","aggressive_fma","alternate_sextload_cvt_f32_pattern","altnzcv","am","arith_bcc_fusion","arith_cbz_fusion","ccdp","ccidx","ccpp","complxnum","contextidr_el2","crc","disable_latency_sched_heuristic","dit","dotprod","el2vmsa","el3","flagm","fp16fml","fp_armv8","fptoint","fullfp16","fuse_address","fuse_arith_logic","fuse_crypto_eor","fuse_csel","fuse_literals","jsconv","lor","lse","lse2","max_interleave_factor_4","mpam","neon","no_zcz_fpr64","nv","pan","pan_rwv","pauth","perfmon","predres","ras","rcpc","rcpc_immo","rdm","sb","sel2","sha2","sha3","specrestrict","ssbs","store_pair_suppress","tlb_rmi","tracev8_4","uaops","v8_1a","v8_2a","v8_3a","v8_4a","v8a","vh","zcm_fpr128","zcm_gpr64","zcz_fpr128","zcz_gpr32","zcz_gpr64"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-macos.15.0...27.0-none","zig_version":"0.17.1"}}
import ZigLean


namespace Floatops.Gen.V0_17_1.H_64617277696e

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- What computes this profile's transcendental calls (premise MTH-02). -/
def libmImpl : Zig.LibmImpl := { key := "[\"0.17.1\",\"aarch64-macos.15.0...27.0-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"max_interleave_factor_4\",\"mpam\",\"neon\",\"no_zcz_fpr64\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr128\",\"zcm_gpr64\",\"zcz_fpr128\",\"zcz_gpr32\",\"zcz_gpr64\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]", folds := true }

structure cmp64Locals where
  m : BitVec 8
  deriving Inhabited

inductive cmp64Exit where
  | ret (v : BitVec 8)
  | br4
  | br12
  | br20
  | br28
  | br36
  | br44

def cmp64 (p0 : Zig.F64) (p1 : Zig.F64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with m := (0 : BitVec 8) })
    match ← ((do
      let i5 ← pure (Zig.Float.lt p0 p1)
      if i5 then (do
        let i7 ← pure ((← get).m)
        let i8 ← pure (i7 ||| (1 : BitVec 8))
        let _i9 ← modify (fun s => { s with m := i8 })
        pure .br4)
      else (do
        pure .br4)) : Zig.M cmp64Locals cmp64Exit) with
    | .br4 => (do
      match ← ((do
        let i13 ← pure (Zig.Float.le p0 p1)
        if i13 then (do
          let i15 ← pure ((← get).m)
          let i16 ← pure (i15 ||| (2 : BitVec 8))
          let _i17 ← modify (fun s => { s with m := i16 })
          pure .br12)
        else (do
          pure .br12)) : Zig.M cmp64Locals cmp64Exit) with
      | .br12 => (do
        match ← ((do
          let i21 ← pure (Zig.Float.eq p0 p1)
          if i21 then (do
            let i23 ← pure ((← get).m)
            let i24 ← pure (i23 ||| (4 : BitVec 8))
            let _i25 ← modify (fun s => { s with m := i24 })
            pure .br20)
          else (do
            pure .br20)) : Zig.M cmp64Locals cmp64Exit) with
        | .br20 => (do
          match ← ((do
            let i29 ← pure (Zig.Float.ne p0 p1)
            if i29 then (do
              let i31 ← pure ((← get).m)
              let i32 ← pure (i31 ||| (8 : BitVec 8))
              let _i33 ← modify (fun s => { s with m := i32 })
              pure .br28)
            else (do
              pure .br28)) : Zig.M cmp64Locals cmp64Exit) with
          | .br28 => (do
            match ← ((do
              let i37 ← pure (Zig.Float.ge p0 p1)
              if i37 then (do
                let i39 ← pure ((← get).m)
                let i40 ← pure (i39 ||| (16 : BitVec 8))
                let _i41 ← modify (fun s => { s with m := i40 })
                pure .br36)
              else (do
                pure .br36)) : Zig.M cmp64Locals cmp64Exit) with
            | .br36 => (do
              match ← ((do
                let i45 ← pure (Zig.Float.gt p0 p1)
                if i45 then (do
                  let i47 ← pure ((← get).m)
                  let i48 ← pure (i47 ||| (32 : BitVec 8))
                  let _i49 ← modify (fun s => { s with m := i48 })
                  pure .br44)
                else (do
                  pure .br44)) : Zig.M cmp64Locals cmp64Exit) with
              | .br44 => (do
                let i52 ← pure ((← get).m)
                pure (.ret i52))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.M cmp64Locals cmp64Exit).run' (default : cmp64Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cmp64

structure divExact64Locals where
  deriving Inhabited

inductive divExact64Exit where
  | ret (v : Zig.F64)
  | br5

def divExact64 (p0 : Zig.F64) (p1 : Zig.F64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i2 ← Zig.Float.divExactTrunc p0 p1 (Zig.Float.divRt016 p0 p1)
    let i3 ← Zig.Float.floorChk i2
    let i4 ← pure (Zig.Float.eq i2 i3)
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site divExact64Locals 8 .panic))) : Zig.M divExact64Locals divExact64Exit) with
    | .br5 => (do
      pure (.ret i2))
    | e => pure e) : Zig.M divExact64Locals divExact64Exit).run' (default : divExact64Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] divExact64

structure op128Locals where
  deriving Inhabited

inductive op128Exit where
  | ret (v : Zig.F128)
  | br5 (v : Zig.F128)
  | br4 (v : Zig.F128)

def op128 (p0 : BitVec 8) (p1 : Zig.F128) (p2 : Zig.F128) (p3 : Zig.F128) : Zig.MemM (Zig.F128) := do
  let e ← ((do
    match ← ((do
      match ← ((do
        if p0 == (0 : BitVec 8) then (do
          let i8 ← pure (Zig.Float.add p1 p2)
          pure (.br5 i8))
        else (do
          if p0 == (1 : BitVec 8) then (do
            let i10 ← pure (Zig.Float.sub p1 p2)
            pure (.br5 i10))
          else (do
            if p0 == (2 : BitVec 8) then (do
              let i12 ← pure (Zig.Float.mulRt p1 p2)
              pure (.br5 i12))
            else (do
              if p0 == (3 : BitVec 8) then (do
                let i14 ← pure (Zig.Float.divRt016 p1 p2)
                pure (.br5 i14))
              else (do
                if p0 == (4 : BitVec 8) then (do
                  let i16 ← pure (Zig.Float.fmaRt017Fused p1 p2 p3)
                  pure (.br5 i16))
                else (do
                  if p0 == (5 : BitVec 8) then (do
                    let i18 ← pure (Zig.Float.divTruncRt016 p1 p2)
                    pure (.br5 i18))
                  else (do
                    if p0 == (6 : BitVec 8) then (do
                      let i20 ← pure (Zig.Float.divFloorRt016 p1 p2)
                      pure (.br5 i20))
                    else (do
                      if p0 == (7 : BitVec 8) then (do
                        let i22 ← Zig.Float.remRtChk p1 p2
                        pure (.br5 i22))
                      else (do
                        if p0 == (8 : BitVec 8) then (do
                          let i24 ← Zig.Float.modRtChk p1 p2
                          pure (.br5 i24))
                        else (do
                          if p0 == (9 : BitVec 8) then (do
                            let i26 ← pure (Zig.Float.sqrt p1)
                            pure (.br5 i26))
                          else (do
                            if p0 == (10 : BitVec 8) then (do
                              let i28 ← Zig.Float.floorChk p1
                              pure (.br5 i28))
                            else (do
                              if p0 == (11 : BitVec 8) then (do
                                let i30 ← Zig.Float.ceilChk p1
                                pure (.br5 i30))
                              else (do
                                if p0 == (12 : BitVec 8) then (do
                                  let i32 ← Zig.Float.truncChk p1
                                  pure (.br5 i32))
                                else (do
                                  if p0 == (13 : BitVec 8) then (do
                                    let i34 ← Zig.Float.roundChk p1
                                    pure (.br5 i34))
                                  else (do
                                    if p0 == (14 : BitVec 8) then (do
                                      let i36 ← pure (Zig.Float.abs p1)
                                      pure (.br5 i36))
                                    else (do
                                      if p0 == (15 : BitVec 8) then (do
                                        let i38 ← pure (Zig.Float.neg p1)
                                        pure (.br5 i38))
                                      else (do
                                        if p0 == (16 : BitVec 8) then (do
                                          let i40 ← Zig.Float.minChk p1 p2
                                          pure (.br5 i40))
                                        else (do
                                          if p0 == (17 : BitVec 8) then (do
                                            let i42 ← Zig.Float.maxChk p1 p2
                                            pure (.br5 i42))
                                          else (do
                                            if p0 == (18 : BitVec 8) then (do
                                              let i44 ← Zig.callM (Zig.Float.libmCall libmImpl .sin p1)
                                              pure (.br5 i44))
                                            else (do
                                              if p0 == (19 : BitVec 8) then (do
                                                let i46 ← Zig.callM (Zig.Float.libmCall libmImpl .cos p1)
                                                pure (.br5 i46))
                                              else (do
                                                if p0 == (20 : BitVec 8) then (do
                                                  let i48 ← Zig.callM (Zig.Float.libmCall libmImpl .tan p1)
                                                  pure (.br5 i48))
                                                else (do
                                                  if p0 == (21 : BitVec 8) then (do
                                                    let i50 ← Zig.callM (Zig.Float.libmCall libmImpl .exp p1)
                                                    pure (.br5 i50))
                                                  else (do
                                                    if p0 == (22 : BitVec 8) then (do
                                                      let i52 ← Zig.callM (Zig.Float.libmCall libmImpl .exp2 p1)
                                                      pure (.br5 i52))
                                                    else (do
                                                      if p0 == (23 : BitVec 8) then (do
                                                        let i54 ← Zig.callM (Zig.Float.libmCall libmImpl .log p1)
                                                        pure (.br5 i54))
                                                      else (do
                                                        if p0 == (24 : BitVec 8) then (do
                                                          let i56 ← Zig.callM (Zig.Float.libmCall libmImpl .log2 p1)
                                                          pure (.br5 i56))
                                                        else (do
                                                          if p0 == (25 : BitVec 8) then (do
                                                            let i58 ← Zig.callM (Zig.Float.libmCall libmImpl .log10 p1)
                                                            pure (.br5 i58))
                                                          else (do
                                                            pure (.br5 p1)))))))))))))))))))))))))))) : Zig.MM op128Locals op128Exit) with
      | .br5 v5 => (do
        pure (.br4 v5))
      | e => pure e) : Zig.MM op128Locals op128Exit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.MM op128Locals op128Exit).run' (default : op128Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] op128

structure op16Locals where
  deriving Inhabited

inductive op16Exit where
  | ret (v : Zig.F16)
  | br5 (v : Zig.F16)
  | br4 (v : Zig.F16)

def op16 (p0 : BitVec 8) (p1 : Zig.F16) (p2 : Zig.F16) (p3 : Zig.F16) : Zig.MemM (Zig.F16) := do
  let e ← ((do
    match ← ((do
      match ← ((do
        if p0 == (0 : BitVec 8) then (do
          let i8 ← pure (Zig.Float.add p1 p2)
          pure (.br5 i8))
        else (do
          if p0 == (1 : BitVec 8) then (do
            let i10 ← pure (Zig.Float.sub p1 p2)
            pure (.br5 i10))
          else (do
            if p0 == (2 : BitVec 8) then (do
              let i12 ← pure (Zig.Float.mulRt p1 p2)
              pure (.br5 i12))
            else (do
              if p0 == (3 : BitVec 8) then (do
                let i14 ← pure (Zig.Float.divRt016 p1 p2)
                pure (.br5 i14))
              else (do
                if p0 == (4 : BitVec 8) then (do
                  let i16 ← pure (Zig.Float.fmaRt017Fused p1 p2 p3)
                  pure (.br5 i16))
                else (do
                  if p0 == (5 : BitVec 8) then (do
                    let i18 ← pure (Zig.Float.divTruncRt016 p1 p2)
                    pure (.br5 i18))
                  else (do
                    if p0 == (6 : BitVec 8) then (do
                      let i20 ← pure (Zig.Float.divFloorRt016 p1 p2)
                      pure (.br5 i20))
                    else (do
                      if p0 == (7 : BitVec 8) then (do
                        let i22 ← Zig.Float.remRtChk p1 p2
                        pure (.br5 i22))
                      else (do
                        if p0 == (8 : BitVec 8) then (do
                          let i24 ← Zig.Float.modRtChk p1 p2
                          pure (.br5 i24))
                        else (do
                          if p0 == (9 : BitVec 8) then (do
                            let i26 ← pure (Zig.Float.sqrt p1)
                            pure (.br5 i26))
                          else (do
                            if p0 == (10 : BitVec 8) then (do
                              let i28 ← Zig.Float.floorChk p1
                              pure (.br5 i28))
                            else (do
                              if p0 == (11 : BitVec 8) then (do
                                let i30 ← Zig.Float.ceilChk p1
                                pure (.br5 i30))
                              else (do
                                if p0 == (12 : BitVec 8) then (do
                                  let i32 ← Zig.Float.truncChk p1
                                  pure (.br5 i32))
                                else (do
                                  if p0 == (13 : BitVec 8) then (do
                                    let i34 ← Zig.Float.roundChk p1
                                    pure (.br5 i34))
                                  else (do
                                    if p0 == (14 : BitVec 8) then (do
                                      let i36 ← pure (Zig.Float.abs p1)
                                      pure (.br5 i36))
                                    else (do
                                      if p0 == (15 : BitVec 8) then (do
                                        let i38 ← pure (Zig.Float.neg p1)
                                        pure (.br5 i38))
                                      else (do
                                        if p0 == (16 : BitVec 8) then (do
                                          let i40 ← Zig.Float.minChk p1 p2
                                          pure (.br5 i40))
                                        else (do
                                          if p0 == (17 : BitVec 8) then (do
                                            let i42 ← Zig.Float.maxChk p1 p2
                                            pure (.br5 i42))
                                          else (do
                                            if p0 == (18 : BitVec 8) then (do
                                              let i44 ← Zig.callM (Zig.Float.libmCall libmImpl .sin p1)
                                              pure (.br5 i44))
                                            else (do
                                              if p0 == (19 : BitVec 8) then (do
                                                let i46 ← Zig.callM (Zig.Float.libmCall libmImpl .cos p1)
                                                pure (.br5 i46))
                                              else (do
                                                if p0 == (20 : BitVec 8) then (do
                                                  let i48 ← Zig.callM (Zig.Float.libmCall libmImpl .tan p1)
                                                  pure (.br5 i48))
                                                else (do
                                                  if p0 == (21 : BitVec 8) then (do
                                                    let i50 ← Zig.callM (Zig.Float.libmCall libmImpl .exp p1)
                                                    pure (.br5 i50))
                                                  else (do
                                                    if p0 == (22 : BitVec 8) then (do
                                                      let i52 ← Zig.callM (Zig.Float.libmCall libmImpl .exp2 p1)
                                                      pure (.br5 i52))
                                                    else (do
                                                      if p0 == (23 : BitVec 8) then (do
                                                        let i54 ← Zig.callM (Zig.Float.libmCall libmImpl .log p1)
                                                        pure (.br5 i54))
                                                      else (do
                                                        if p0 == (24 : BitVec 8) then (do
                                                          let i56 ← Zig.callM (Zig.Float.libmCall libmImpl .log2 p1)
                                                          pure (.br5 i56))
                                                        else (do
                                                          if p0 == (25 : BitVec 8) then (do
                                                            let i58 ← Zig.callM (Zig.Float.libmCall libmImpl .log10 p1)
                                                            pure (.br5 i58))
                                                          else (do
                                                            pure (.br5 p1)))))))))))))))))))))))))))) : Zig.MM op16Locals op16Exit) with
      | .br5 v5 => (do
        pure (.br4 v5))
      | e => pure e) : Zig.MM op16Locals op16Exit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.MM op16Locals op16Exit).run' (default : op16Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] op16

structure op32Locals where
  deriving Inhabited

inductive op32Exit where
  | ret (v : Zig.F32)
  | br5 (v : Zig.F32)
  | br4 (v : Zig.F32)

def op32 (p0 : BitVec 8) (p1 : Zig.F32) (p2 : Zig.F32) (p3 : Zig.F32) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    match ← ((do
      match ← ((do
        if p0 == (0 : BitVec 8) then (do
          let i8 ← pure (Zig.Float.add p1 p2)
          pure (.br5 i8))
        else (do
          if p0 == (1 : BitVec 8) then (do
            let i10 ← pure (Zig.Float.sub p1 p2)
            pure (.br5 i10))
          else (do
            if p0 == (2 : BitVec 8) then (do
              let i12 ← pure (Zig.Float.mulRt p1 p2)
              pure (.br5 i12))
            else (do
              if p0 == (3 : BitVec 8) then (do
                let i14 ← pure (Zig.Float.divRt016 p1 p2)
                pure (.br5 i14))
              else (do
                if p0 == (4 : BitVec 8) then (do
                  let i16 ← pure (Zig.Float.fmaRt017Fused p1 p2 p3)
                  pure (.br5 i16))
                else (do
                  if p0 == (5 : BitVec 8) then (do
                    let i18 ← pure (Zig.Float.divTruncRt016 p1 p2)
                    pure (.br5 i18))
                  else (do
                    if p0 == (6 : BitVec 8) then (do
                      let i20 ← pure (Zig.Float.divFloorRt016 p1 p2)
                      pure (.br5 i20))
                    else (do
                      if p0 == (7 : BitVec 8) then (do
                        let i22 ← Zig.Float.remRtChk p1 p2
                        pure (.br5 i22))
                      else (do
                        if p0 == (8 : BitVec 8) then (do
                          let i24 ← Zig.Float.modRtChk p1 p2
                          pure (.br5 i24))
                        else (do
                          if p0 == (9 : BitVec 8) then (do
                            let i26 ← pure (Zig.Float.sqrt p1)
                            pure (.br5 i26))
                          else (do
                            if p0 == (10 : BitVec 8) then (do
                              let i28 ← Zig.Float.floorChk p1
                              pure (.br5 i28))
                            else (do
                              if p0 == (11 : BitVec 8) then (do
                                let i30 ← Zig.Float.ceilChk p1
                                pure (.br5 i30))
                              else (do
                                if p0 == (12 : BitVec 8) then (do
                                  let i32 ← Zig.Float.truncChk p1
                                  pure (.br5 i32))
                                else (do
                                  if p0 == (13 : BitVec 8) then (do
                                    let i34 ← Zig.Float.roundChk p1
                                    pure (.br5 i34))
                                  else (do
                                    if p0 == (14 : BitVec 8) then (do
                                      let i36 ← pure (Zig.Float.abs p1)
                                      pure (.br5 i36))
                                    else (do
                                      if p0 == (15 : BitVec 8) then (do
                                        let i38 ← pure (Zig.Float.neg p1)
                                        pure (.br5 i38))
                                      else (do
                                        if p0 == (16 : BitVec 8) then (do
                                          let i40 ← Zig.Float.minChk p1 p2
                                          pure (.br5 i40))
                                        else (do
                                          if p0 == (17 : BitVec 8) then (do
                                            let i42 ← Zig.Float.maxChk p1 p2
                                            pure (.br5 i42))
                                          else (do
                                            if p0 == (18 : BitVec 8) then (do
                                              let i44 ← Zig.callM (Zig.Float.libmCall libmImpl .sin p1)
                                              pure (.br5 i44))
                                            else (do
                                              if p0 == (19 : BitVec 8) then (do
                                                let i46 ← Zig.callM (Zig.Float.libmCall libmImpl .cos p1)
                                                pure (.br5 i46))
                                              else (do
                                                if p0 == (20 : BitVec 8) then (do
                                                  let i48 ← Zig.callM (Zig.Float.libmCall libmImpl .tan p1)
                                                  pure (.br5 i48))
                                                else (do
                                                  if p0 == (21 : BitVec 8) then (do
                                                    let i50 ← Zig.callM (Zig.Float.libmCall libmImpl .exp p1)
                                                    pure (.br5 i50))
                                                  else (do
                                                    if p0 == (22 : BitVec 8) then (do
                                                      let i52 ← Zig.callM (Zig.Float.libmCall libmImpl .exp2 p1)
                                                      pure (.br5 i52))
                                                    else (do
                                                      if p0 == (23 : BitVec 8) then (do
                                                        let i54 ← Zig.callM (Zig.Float.libmCall libmImpl .log p1)
                                                        pure (.br5 i54))
                                                      else (do
                                                        if p0 == (24 : BitVec 8) then (do
                                                          let i56 ← Zig.callM (Zig.Float.libmCall libmImpl .log2 p1)
                                                          pure (.br5 i56))
                                                        else (do
                                                          if p0 == (25 : BitVec 8) then (do
                                                            let i58 ← Zig.callM (Zig.Float.libmCall libmImpl .log10 p1)
                                                            pure (.br5 i58))
                                                          else (do
                                                            pure (.br5 p1)))))))))))))))))))))))))))) : Zig.MM op32Locals op32Exit) with
      | .br5 v5 => (do
        pure (.br4 v5))
      | e => pure e) : Zig.MM op32Locals op32Exit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.MM op32Locals op32Exit).run' (default : op32Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] op32

structure op64Locals where
  deriving Inhabited

inductive op64Exit where
  | ret (v : Zig.F64)
  | br5 (v : Zig.F64)
  | br4 (v : Zig.F64)

def op64 (p0 : BitVec 8) (p1 : Zig.F64) (p2 : Zig.F64) (p3 : Zig.F64) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    match ← ((do
      match ← ((do
        if p0 == (0 : BitVec 8) then (do
          let i8 ← pure (Zig.Float.add p1 p2)
          pure (.br5 i8))
        else (do
          if p0 == (1 : BitVec 8) then (do
            let i10 ← pure (Zig.Float.sub p1 p2)
            pure (.br5 i10))
          else (do
            if p0 == (2 : BitVec 8) then (do
              let i12 ← pure (Zig.Float.mulRt p1 p2)
              pure (.br5 i12))
            else (do
              if p0 == (3 : BitVec 8) then (do
                let i14 ← pure (Zig.Float.divRt016 p1 p2)
                pure (.br5 i14))
              else (do
                if p0 == (4 : BitVec 8) then (do
                  let i16 ← pure (Zig.Float.fmaRt017Fused p1 p2 p3)
                  pure (.br5 i16))
                else (do
                  if p0 == (5 : BitVec 8) then (do
                    let i18 ← pure (Zig.Float.divTruncRt016 p1 p2)
                    pure (.br5 i18))
                  else (do
                    if p0 == (6 : BitVec 8) then (do
                      let i20 ← pure (Zig.Float.divFloorRt016 p1 p2)
                      pure (.br5 i20))
                    else (do
                      if p0 == (7 : BitVec 8) then (do
                        let i22 ← Zig.Float.remRtChk p1 p2
                        pure (.br5 i22))
                      else (do
                        if p0 == (8 : BitVec 8) then (do
                          let i24 ← Zig.Float.modRtChk p1 p2
                          pure (.br5 i24))
                        else (do
                          if p0 == (9 : BitVec 8) then (do
                            let i26 ← pure (Zig.Float.sqrt p1)
                            pure (.br5 i26))
                          else (do
                            if p0 == (10 : BitVec 8) then (do
                              let i28 ← Zig.Float.floorChk p1
                              pure (.br5 i28))
                            else (do
                              if p0 == (11 : BitVec 8) then (do
                                let i30 ← Zig.Float.ceilChk p1
                                pure (.br5 i30))
                              else (do
                                if p0 == (12 : BitVec 8) then (do
                                  let i32 ← Zig.Float.truncChk p1
                                  pure (.br5 i32))
                                else (do
                                  if p0 == (13 : BitVec 8) then (do
                                    let i34 ← Zig.Float.roundChk p1
                                    pure (.br5 i34))
                                  else (do
                                    if p0 == (14 : BitVec 8) then (do
                                      let i36 ← pure (Zig.Float.abs p1)
                                      pure (.br5 i36))
                                    else (do
                                      if p0 == (15 : BitVec 8) then (do
                                        let i38 ← pure (Zig.Float.neg p1)
                                        pure (.br5 i38))
                                      else (do
                                        if p0 == (16 : BitVec 8) then (do
                                          let i40 ← Zig.Float.minChk p1 p2
                                          pure (.br5 i40))
                                        else (do
                                          if p0 == (17 : BitVec 8) then (do
                                            let i42 ← Zig.Float.maxChk p1 p2
                                            pure (.br5 i42))
                                          else (do
                                            if p0 == (18 : BitVec 8) then (do
                                              let i44 ← Zig.callM (Zig.Float.libmCall libmImpl .sin p1)
                                              pure (.br5 i44))
                                            else (do
                                              if p0 == (19 : BitVec 8) then (do
                                                let i46 ← Zig.callM (Zig.Float.libmCall libmImpl .cos p1)
                                                pure (.br5 i46))
                                              else (do
                                                if p0 == (20 : BitVec 8) then (do
                                                  let i48 ← Zig.callM (Zig.Float.libmCall libmImpl .tan p1)
                                                  pure (.br5 i48))
                                                else (do
                                                  if p0 == (21 : BitVec 8) then (do
                                                    let i50 ← Zig.callM (Zig.Float.libmCall libmImpl .exp p1)
                                                    pure (.br5 i50))
                                                  else (do
                                                    if p0 == (22 : BitVec 8) then (do
                                                      let i52 ← Zig.callM (Zig.Float.libmCall libmImpl .exp2 p1)
                                                      pure (.br5 i52))
                                                    else (do
                                                      if p0 == (23 : BitVec 8) then (do
                                                        let i54 ← Zig.callM (Zig.Float.libmCall libmImpl .log p1)
                                                        pure (.br5 i54))
                                                      else (do
                                                        if p0 == (24 : BitVec 8) then (do
                                                          let i56 ← Zig.callM (Zig.Float.libmCall libmImpl .log2 p1)
                                                          pure (.br5 i56))
                                                        else (do
                                                          if p0 == (25 : BitVec 8) then (do
                                                            let i58 ← Zig.callM (Zig.Float.libmCall libmImpl .log10 p1)
                                                            pure (.br5 i58))
                                                          else (do
                                                            pure (.br5 p1)))))))))))))))))))))))))))) : Zig.MM op64Locals op64Exit) with
      | .br5 v5 => (do
        pure (.br4 v5))
      | e => pure e) : Zig.MM op64Locals op64Exit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.MM op64Locals op64Exit).run' (default : op64Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] op64

structure op80Locals where
  deriving Inhabited

inductive op80Exit where
  | ret (v : Zig.F80)
  | br5 (v : Zig.F80)
  | br4 (v : Zig.F80)

def op80 (p0 : BitVec 8) (p1 : Zig.F80) (p2 : Zig.F80) (p3 : Zig.F80) : Zig.MemM (Zig.F80) := do
  let e ← ((do
    match ← ((do
      match ← ((do
        if p0 == (0 : BitVec 8) then (do
          let i8 ← Zig.Float.softF80Chk [p1, p2] (pure (Zig.Float.add p1 p2))
          pure (.br5 i8))
        else (do
          if p0 == (1 : BitVec 8) then (do
            let i10 ← Zig.Float.softF80Chk [p1, p2] (pure (Zig.Float.sub p1 p2))
            pure (.br5 i10))
          else (do
            if p0 == (2 : BitVec 8) then (do
              let i12 ← Zig.Float.softF80Chk [p1, p2] (pure (Zig.Float.mulRt p1 p2))
              pure (.br5 i12))
            else (do
              if p0 == (3 : BitVec 8) then (do
                let i14 ← Zig.Float.softF80Chk [p1, p2] (pure (Zig.Float.divXf3 p1 p2))
                pure (.br5 i14))
              else (do
                if p0 == (4 : BitVec 8) then (do
                  let i16 ← Zig.Float.softF80Chk [p1, p2, p3] (pure (Zig.Float.fmaRt017Fused p1 p2 p3))
                  pure (.br5 i16))
                else (do
                  if p0 == (5 : BitVec 8) then (do
                    let i18 ← Zig.Float.softF80Chk [p1, p2] (pure (Zig.Float.divTruncXf3 p1 p2))
                    pure (.br5 i18))
                  else (do
                    if p0 == (6 : BitVec 8) then (do
                      let i20 ← Zig.Float.softF80Chk [p1, p2] (pure (Zig.Float.divFloorXf3 p1 p2))
                      pure (.br5 i20))
                    else (do
                      if p0 == (7 : BitVec 8) then (do
                        let i22 ← Zig.Float.softF80Chk [p1, p2] (Zig.Float.remRtChk p1 p2)
                        pure (.br5 i22))
                      else (do
                        if p0 == (8 : BitVec 8) then (do
                          let i24 ← Zig.Float.softF80Chk [p1, p2] (Zig.Float.modRtChk p1 p2)
                          pure (.br5 i24))
                        else (do
                          if p0 == (9 : BitVec 8) then (do
                            let i26 ← Zig.Float.softF80Chk [p1] (pure (Zig.Float.sqrt p1))
                            pure (.br5 i26))
                          else (do
                            if p0 == (10 : BitVec 8) then (do
                              let i28 ← Zig.Float.softF80Chk [p1] (Zig.Float.floorChk p1)
                              pure (.br5 i28))
                            else (do
                              if p0 == (11 : BitVec 8) then (do
                                let i30 ← Zig.Float.softF80Chk [p1] (Zig.Float.ceilChk p1)
                                pure (.br5 i30))
                              else (do
                                if p0 == (12 : BitVec 8) then (do
                                  let i32 ← Zig.Float.softF80Chk [p1] (Zig.Float.truncRt017Chk p1)
                                  pure (.br5 i32))
                                else (do
                                  if p0 == (13 : BitVec 8) then (do
                                    let i34 ← Zig.Float.softF80Chk [p1] (Zig.Float.roundChk p1)
                                    pure (.br5 i34))
                                  else (do
                                    if p0 == (14 : BitVec 8) then (do
                                      let i36 ← pure (Zig.Float.abs p1)
                                      pure (.br5 i36))
                                    else (do
                                      if p0 == (15 : BitVec 8) then (do
                                        let i38 ← pure (Zig.Float.neg p1)
                                        pure (.br5 i38))
                                      else (do
                                        if p0 == (16 : BitVec 8) then (do
                                          let i40 ← Zig.Float.softF80Chk [p1, p2] (Zig.Float.minChk p1 p2)
                                          pure (.br5 i40))
                                        else (do
                                          if p0 == (17 : BitVec 8) then (do
                                            let i42 ← Zig.Float.softF80Chk [p1, p2] (Zig.Float.maxChk p1 p2)
                                            pure (.br5 i42))
                                          else (do
                                            if p0 == (18 : BitVec 8) then (do
                                              let i44 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .sin p1))
                                              pure (.br5 i44))
                                            else (do
                                              if p0 == (19 : BitVec 8) then (do
                                                let i46 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .cos p1))
                                                pure (.br5 i46))
                                              else (do
                                                if p0 == (20 : BitVec 8) then (do
                                                  let i48 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .tan p1))
                                                  pure (.br5 i48))
                                                else (do
                                                  if p0 == (21 : BitVec 8) then (do
                                                    let i50 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .exp p1))
                                                    pure (.br5 i50))
                                                  else (do
                                                    if p0 == (22 : BitVec 8) then (do
                                                      let i52 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .exp2 p1))
                                                      pure (.br5 i52))
                                                    else (do
                                                      if p0 == (23 : BitVec 8) then (do
                                                        let i54 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .log p1))
                                                        pure (.br5 i54))
                                                      else (do
                                                        if p0 == (24 : BitVec 8) then (do
                                                          let i56 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .log2 p1))
                                                          pure (.br5 i56))
                                                        else (do
                                                          if p0 == (25 : BitVec 8) then (do
                                                            let i58 ← (do Zig.Float.softF80Chk [p1] (pure ()); Zig.callM (Zig.Float.libmCall libmImpl .log10 p1))
                                                            pure (.br5 i58))
                                                          else (do
                                                            pure (.br5 p1)))))))))))))))))))))))))))) : Zig.MM op80Locals op80Exit) with
      | .br5 v5 => (do
        pure (.br4 v5))
      | e => pure e) : Zig.MM op80Locals op80Exit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.MM op80Locals op80Exit).run' (default : op80Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] op80

end Floatops.Gen.V0_17_1.H_64617277696e