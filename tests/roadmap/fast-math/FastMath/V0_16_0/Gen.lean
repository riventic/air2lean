-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace FastMath.V0_16_0

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

structure runLocals where
  s : Zig.FExpr .f64
  local5 : BitVec 64
  deriving Inhabited

inductive runExit where
  | ret (v : Zig.F64)
  | br16
  | br24
  | br21
  | rep22

def run.again22 : runExit → Bool
  | .rep22 => true
  | _ => false

def run.loop22 (i9 : Zig.Slice) (i12 : Zig.Slice) (i13 : BitVec 64) : Zig.MM runLocals runExit := do
  Zig.callM Zig.tick
  let i23 ← pure ((← get).local5)
  match ← ((do
    let i25 ← pure (i23)
    let i26 ← pure (i13)
    let i27 ← pure (Zig.lt false i25 i26)
    if i27 then (do
      let i29 ← Zig.callM (Zig.checkIndex i9.len i23 >>= fun _ => Zig.load (Zig.F64) 8 (i9.ptr.elem 8 i23))
      let i30 ← Zig.callM (Zig.checkIndex i12.len i23 >>= fun _ => Zig.load (Zig.F64) 8 (i12.ptr.elem 8 i23))
      let i31 ← pure ((← get).s)
      let i56 ← pure (Zig.FExpr.leaf i29)
      let i57 ← pure (Zig.FExpr.leaf i30)
      let i32 ← Zig.Float.fastMul i56 i57
      let i33 ← Zig.Float.fastAdd i31 i32
      let _i34 ← modify (fun s => { s with s := i33 })
      pure .br24)
    else (do
      pure .br21)) : Zig.MM runLocals runExit) with
  | .br24 => (do
    let i37 ← Zig.add false i23 (1 : BitVec 64) (safe := false)
    let _i38 ← modify (fun s => { s with local5 := i37 })
    pure .rep22)
  | e => pure e

def run (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i55 ← pure (Zig.FExpr.leaf (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64))
    let _i4 ← modify (fun s => { s with s := i55 })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p0
    let i8 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i9 ← pure (⟨i7, i8⟩ : Zig.Slice)
    let i10 ← pure p1
    let i11 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
    let i13 ← pure i9.len
    let i14 ← pure i12.len
    let i15 ← pure (i13 == i14)
    match ← ((do
      if i15 then (do
        pure .br16)
      else (do
        throw (.site runLocals 19 .panic))) : Zig.MM runLocals runExit) with
    | .br16 => (do
      match ← ((do
        Zig.loop (run.loop22 i9 i12 i13) run.again22) : Zig.MM runLocals runExit) with
      | .br21 => (do
        let i40 ← pure ((← get).s)
        let i58 ← Zig.callM (Zig.Float.fastObserve i40)
        pure (.ret i58))
      | e => pure e)
    | e => pure e) : Zig.MM runLocals runExit).run' (default : runLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] run.loop22 run

end FastMath.V0_16_0