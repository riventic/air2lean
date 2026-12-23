-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace EnvDiscard16

structure Io_Writer_VTable where
  drain : Zig.Ptr
  sendFile : Zig.Ptr
  flush : Zig.Ptr
  rebase : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Writer_VTable :=
  Zig.Enc.record 32 8 (fun (v : Io_Writer_VTable) => (v.drain, v.sendFile, v.flush, v.rebase)) (fun t => ({ drain := t.1, sendFile := t.2.1, flush := t.2.2.1, rebase := t.2.2.2 } : Io_Writer_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Ptr))))))

structure Io_Writer where
  vtable : Zig.Ptr
  buffer : Zig.Slice
  «end» : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Writer :=
  Zig.Enc.record 32 8 (fun (v : Io_Writer) => (v.vtable, v.buffer, v.«end»)) (fun t => ({ vtable := t.1, buffer := t.2.1, «end» := t.2.2 } : Io_Writer)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (BitVec 64)))))

structure Io_Writer_Discarding where
  count : BitVec 64
  writer : Io_Writer
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Writer_Discarding :=
  Zig.Enc.record 40 8 (fun (v : Io_Writer_Discarding) => (v.count, v.writer)) (fun t => ({ count := t.1, writer := t.2 } : Io_Writer_Discarding)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Io_Writer))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure drainLocals where
  written : BitVec 64
  local31 : BitVec 64
  deriving Inhabited

inductive drainExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br12
  | br21
  | br37
  | br34
  | rep35

def drain.again35 : drainExit → Bool
  | .rep35 => true
  | _ => false

def drain.loop35 (i17 : Zig.Slice) (i33 : BitVec 64) : Zig.MM drainLocals drainExit := do
  Zig.callM Zig.tick
  let i36 ← pure ((← get).local31)
  match ← ((do
    let i38 ← pure (i36)
    let i39 ← pure (i33)
    let i40 ← pure (Zig.lt false i38 i39)
    if i40 then (do
      let i42 ← Zig.callM (Zig.checkIndex i17.len i36 >>= fun _ => Zig.load (Zig.Slice) 8 (i17.ptr.elem 16 i36))
      let i43 ← pure ((← get).written)
      let i44 ← pure i42.len
      let i45 ← Zig.add false i43 i44
      let _i46 ← modify (fun s => { s with written := i45 })
      pure .br37)
    else (do
      pure .br34)) : Zig.MM drainLocals drainExit) with
  | .br37 => (do
    let i49 ← Zig.add false i36 (1 : BitVec 64) (safe := false)
    let _i50 ← modify (fun s => { s with local31 := i49 })
    pure .rep35)
  | e => pure e

def drain (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.MemM (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i3 ← (do let q ← Zig.callM (Zig.ptrProject p0 (·.add (-(8 : Int)))); Zig.callM (Zig.checkParent 40 8 q >>= fun _ => pure q))
    let i4 ← pure (i3)
    let i5 ← pure p1.len
    let i6 ← Zig.sub false i5 (1 : BitVec 64)
    let i7 ← pure p1.ptr
    let i8 ← pure i7
    let i9 ← Zig.sub false i6 (0 : BitVec 64) (safe := false)
    let i10 ← pure p1.len
    let i11 ← pure (Zig.le false i6 i10)
    match ← ((do
      if i11 then (do
        pure .br12)
      else (do
        throw (.site drainLocals 15 .outOfBounds))) : Zig.MM drainLocals drainExit) with
    | .br12 => (do
      let i17 ← Zig.callM (Zig.checkSliceEnd p1.len (0 : BitVec 64) i9 0 >>= fun _ => pure (⟨i8, i9⟩ : Zig.Slice))
      let i18 ← pure i17.len
      let i19 ← pure p1.len
      let i20 ← pure (Zig.lt false i18 i19)
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site drainLocals 24 .outOfBounds))) : Zig.MM drainLocals drainExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkIndex p1.len i18 >>= fun _ => Zig.load (Zig.Slice) 8 (p1.ptr.elem 16 i18))
        let i28 ← pure i26.len
        let i29 ← Zig.mul false i28 p2
        let _i30 ← modify (fun s => { s with written := i29 })
        let _i32 ← modify (fun s => { s with local31 := (0 : BitVec 64) })
        let i33 ← pure i17.len
        match ← ((do
          Zig.loop (drain.loop35 i17 i33) drain.again35) : Zig.MM drainLocals drainExit) with
        | .br34 => (do
          let i52 ← pure i4
          let i53 ← Zig.load (BitVec 64) 8 i52
          let i54 ← Zig.callM (Zig.ptrProject p0 (·.add 24))
          let i55 ← Zig.load (BitVec 64) 8 i54
          let i56 ← pure ((← get).written)
          let i57 ← Zig.add false i55 i56
          let i58 ← pure (i57)
          let i59 ← Zig.add false i53 i58
          let _i60 ← Zig.store (α := BitVec 64) 8 i52 i59
          let i61 ← Zig.callM (Zig.ptrProject p0 (·.add 24))
          let _i62 ← Zig.store (α := BitVec 64) 8 i61 (0 : BitVec 64)
          let i63 ← pure ((← get).written)
          let i64 ← pure ((.ok i63) : Except Zig.ErrName (BitVec 64))
          pure (.ret i64))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM drainLocals drainExit).run' (default : drainLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] drain.loop35 drain

end EnvDiscard16