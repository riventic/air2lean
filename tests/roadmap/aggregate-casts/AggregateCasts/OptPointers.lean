-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace AggregateCasts.OptPointers

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure optAddrLocals where
  deriving Inhabited

inductive optAddrExit where
  | ret (v : BitVec 64)

def optAddr (p0 : Option (Zig.Ptr)) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    pure (.ret i1)) : Zig.MM optAddrLocals optAddrExit).run' (default : optAddrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optAddr

structure optAlignUnwrapLocals where
  deriving Inhabited

inductive optAlignUnwrapExit where
  | ret (v : Zig.Ptr)
  | br3
  | br10

def optAlignUnwrap (p0 : Option (Zig.Ptr)) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i2 ← pure (i1 != (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site optAlignUnwrapLocals 6 .panic))) : Zig.MM optAlignUnwrapLocals optAlignUnwrapExit) with
    | .br3 => (do
      let i8 ← pure (i1 &&& (3 : BitVec 64))
      let i9 ← pure (i8 == (0 : BitVec 64))
      match ← ((do
        if i9 then (do
          pure .br10)
        else (do
          throw (.site optAlignUnwrapLocals 13 .panic))) : Zig.MM optAlignUnwrapLocals optAlignUnwrapExit) with
      | .br10 => (do
        let i15 ← (do Zig.callM ((p0).forM (fun p => Zig.checkAlign 4 p)); Zig.optPtrUnwrap p0)
        pure (.ret i15))
      | e => pure e)
    | e => pure e) : Zig.MM optAlignUnwrapLocals optAlignUnwrapExit).run' (default : optAlignUnwrapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optAlignUnwrap

structure optFromAddrLocals where
  deriving Inhabited

inductive optFromAddrExit where
  | ret (v : Option (Zig.Ptr))
  | br3

def optFromAddr (p0 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i1 ← pure (p0 &&& (3 : BitVec 64))
    let i2 ← pure (i1 == (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site optFromAddrLocals 6 .panic))) : Zig.MM optFromAddrLocals optFromAddrExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkAddr 4 false (p0).toNat >>= fun _ => Zig.optPtrFromAddr (p0).toNat)
      pure (.ret i8))
    | e => pure e) : Zig.MM optFromAddrLocals optFromAddrExit).run' (default : optFromAddrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optFromAddr

structure optUnwrapLocals where
  deriving Inhabited

inductive optUnwrapExit where
  | ret (v : Zig.Ptr)
  | br3

def optUnwrap (p0 : Option (Zig.Ptr)) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i2 ← pure (i1 != (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site optUnwrapLocals 6 .panic))) : Zig.MM optUnwrapLocals optUnwrapExit) with
    | .br3 => (do
      let i8 ← Zig.optPtrUnwrap p0
      pure (.ret i8))
    | e => pure e) : Zig.MM optUnwrapLocals optUnwrapExit).run' (default : optUnwrapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optUnwrap

structure ptrWrapLocals where
  deriving Inhabited

inductive ptrWrapExit where
  | ret (v : Option (Zig.Ptr))

def ptrWrap (p0 : Zig.Ptr) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i1 ← pure (some p0)
    pure (.ret i1)) : Zig.MM ptrWrapLocals ptrWrapExit).run' (default : ptrWrapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] ptrWrap

end AggregateCasts.OptPointers