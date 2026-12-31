-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace FastMath.V0_14_1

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
  | br14
  | br22
  | br19
  | rep20

def run.again20 : runExit → Bool
  | .rep20 => true
  | _ => false

def run.loop20 (i8 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM runLocals runExit := do
  Zig.callM Zig.tick
  let i21 ← pure ((← get).local5)
  match ← ((do
    let i23 ← pure (i21)
    let i24 ← pure (i11)
    let i25 ← pure (Zig.lt false i23 i24)
    if i25 then (do
      let i27 ← Zig.callM (Zig.checkIndex i8.len i21 >>= fun _ => Zig.load (Zig.F64) 8 (i8.ptr.elem 8 i21))
      let i28 ← Zig.callM (Zig.checkIndex i10.len i21 >>= fun _ => Zig.load (Zig.F64) 8 (i10.ptr.elem 8 i21))
      let i29 ← pure ((← get).s)
      let i54 ← pure (Zig.FExpr.leaf i27)
      let i55 ← pure (Zig.FExpr.leaf i28)
      let i30 ← Zig.Float.fastMul i54 i55
      let i31 ← Zig.Float.fastAdd i29 i30
      let _i32 ← modify (fun s => { s with s := i31 })
      pure .br22)
    else (do
      pure .br19)) : Zig.MM runLocals runExit) with
  | .br22 => (do
    let i35 ← Zig.add false i21 (1 : BitVec 64) (safe := false)
    let _i36 ← modify (fun s => { s with local5 := i35 })
    pure .rep20)
  | e => pure e

def run (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i53 ← pure (Zig.FExpr.leaf (Zig.Float.ofBits (0 : BitVec 64) : Zig.F64))
    let _i4 ← modify (fun s => { s with s := i53 })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure p0
    let i8 ← pure (⟨i7, p2⟩ : Zig.Slice)
    let i9 ← pure p1
    let i10 ← pure (⟨i9, p2⟩ : Zig.Slice)
    let i11 ← pure i8.len
    let i12 ← pure i10.len
    let i13 ← pure (i11 == i12)
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site runLocals 17 .panic))) : Zig.MM runLocals runExit) with
    | .br14 => (do
      match ← ((do
        Zig.loop (run.loop20 i8 i10 i11) run.again20) : Zig.MM runLocals runExit) with
      | .br19 => (do
        let i38 ← pure ((← get).s)
        let i56 ← Zig.callM (Zig.Float.fastObserve i38)
        pure (.ret i56))
      | e => pure e)
    | e => pure e) : Zig.MM runLocals runExit).run' (default : runLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] run.loop20 run

end FastMath.V0_14_1