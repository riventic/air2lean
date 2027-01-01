-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Dispatch

structure countdownLocals where
  local1 : BitVec 8
  local3 : BitVec 8
  dispatchValue5 : BitVec 8
  dispatchValue8 : BitVec 8
  deriving Inhabited

inductive countdownExit where
  | ret (v : BitVec 8)
  | dispatch5 (v : BitVec 8)
  | dispatch8 (v : BitVec 8)

def countdown.again8 : countdownExit → Bool
  | .dispatch8 _ => true
  | _ => false

def countdown.again5 : countdownExit → Bool
  | .dispatch5 _ => true
  | _ => false

def countdown.loop8  : Zig.M countdownLocals countdownExit := do
  let dispatchValue := (← get).dispatchValue8
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 8) then (do
      pure (.dispatch5 (1 : BitVec 8)))
    else (do
      let i9 ← pure ((← get).local1)
      let i10 ← pure (Zig.subWrap i9 (1 : BitVec 8))
      let _i11 ← modify (fun s => { s with local1 := i10 })
      let i12 ← pure ((← get).local3)
      let i13 ← pure (Zig.addWrap i12 (2 : BitVec 8))
      let _i14 ← modify (fun s => { s with local3 := i13 })
      pure (.dispatch8 i10))) : Zig.M countdownLocals countdownExit)
  match dispatchExit with
  | .dispatch8 dispatchValue => do
    let _i8 ← modify fun s => { s with dispatchValue8 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def countdown.loop5  : Zig.M countdownLocals countdownExit := do
  let dispatchValue := (← get).dispatchValue5
  let dispatchExit ← ((do
    if dispatchValue == (0 : BitVec 8) then (do
      let i7 ← pure ((← get).local1)
      let _i8 ← modify fun s => { s with dispatchValue8 := i7 }
      Zig.loop (countdown.loop8 ) countdown.again8)
    else (do
      if dispatchValue == (1 : BitVec 8) then (do
        let i17 ← pure ((← get).local3)
        pure (.ret i17))
      else (do
        pure (.ret (99 : BitVec 8))))) : Zig.M countdownLocals countdownExit)
  match dispatchExit with
  | .dispatch5 dispatchValue => do
    let _i5 ← modify fun s => { s with dispatchValue5 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def countdown (p0 : BitVec 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 8) })
    let _i5 ← modify fun s => { s with dispatchValue5 := (0 : BitVec 8) }
    Zig.loop (countdown.loop5 ) countdown.again5) : Zig.M countdownLocals countdownExit).run' (default : countdownLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] countdown.loop8 countdown.loop5 countdown

end Dispatch