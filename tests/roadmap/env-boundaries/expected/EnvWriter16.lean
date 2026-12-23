-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*Io.Writer, []const []const u8, usize) error{WriteFailed}!usize"},{"field":"call1","type":"fn (*Io.Writer) error{WriteFailed}!void"}],"interfaces":[{"contract":"Zig.writerDrainPre","interface":"std.Io.Writer","premise":"EXT-05","struct":"Io.Writer.VTable"}]}
import ZigLean


namespace EnvWriter16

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

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (*Io.Writer, []const []const u8, usize) error{WriteFailed}!usize` -/
  call0 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (BitVec 64) → Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64))
  /-- `fn (*Io.Writer) error{WriteFailed}!void` -/
  call1 : Zig.Ptr → (Zig.Ptr) → Zig.ConcM Tgt (Except Zig.ErrName (Unit))

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ := throw .illegal
  call1 _ _ := throw .illegal

structure Io_Writer_flushLocals where
  deriving Inhabited

inductive Io_Writer_flushExit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_Writer_flush [Ext] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 16))
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← (Zig.callC (Zig.extCall (Ext.call1 i4 p0)))
    pure (.ret i5)) : Zig.CM Tgt Io_Writer_flushLocals Io_Writer_flushExit).run' (default : Io_Writer_flushLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Writer_flush

structure Io_Writer_writeLocals where
  local64 : Zig.Ptr
  deriving Inhabited

inductive Io_Writer_writeExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br24
  | br33
  | br45
  | br2

def Io_Writer_write [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let s64 ← Zig.allocStack 16 8
  let e ← ((do
    match ← ((do
      let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
      let i4 ← Zig.load (BitVec 64) 8 i3
      let i5 ← pure p1.len
      let i6 ← Zig.add false i4 i5
      let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let i8 ← Zig.callMC (Zig.ptrProject i7 (·.add 8))
      let i9 ← Zig.load (BitVec 64) 8 i8
      let i10 ← pure (i6)
      let i11 ← pure (i9)
      let i12 ← pure (Zig.le false i10 i11)
      if i12 then (do
        let i14 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
        let i15 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
        let i16 ← Zig.load (BitVec 64) 8 i15
        let i17 ← pure p1.len
        let i18 ← Zig.load (Zig.Slice) 8 i14
        let i19 ← pure i18.ptr
        let i20 ← Zig.callMC (Zig.ptrProject i19 (·.elem 1 i16))
        let i21 ← Zig.add false i16 i17 (safe := false)
        let i22 ← pure i18.len
        let i23 ← pure (Zig.le false i21 i22)
        match ← ((do
          if i23 then (do
            pure .br24)
          else (do
            throw (.site Io_Writer_writeLocals 27 .outOfBounds))) : Zig.CM Tgt Io_Writer_writeLocals Io_Writer_writeExit) with
        | .br24 => (do
          let i29 ← Zig.callMC (Zig.checkSliceEnd i18.len i16 i17 0 >>= fun _ => pure (⟨i20, i17⟩ : Zig.Slice))
          let i30 ← pure i29.len
          let i31 ← pure p1.len
          let i32 ← pure (i30 == i31)
          match ← ((do
            if i32 then (do
              pure .br33)
            else (do
              throw (.site Io_Writer_writeLocals 36 .panic))) : Zig.CM Tgt Io_Writer_writeLocals Io_Writer_writeExit) with
          | .br33 => (do
            let i38 ← pure p1.ptr
            let i39 ← pure i29.ptr
            let i40 ← Zig.callMC (Zig.ptrProject i38 (·.elem 1 i30))
            let i41 ← Zig.callMC (Zig.ptrProject i39 (·.elem 1 i30))
            let i42 ← Zig.callMC (Zig.ptrLe i40 i39)
            let i43 ← Zig.callMC (Zig.ptrLe i41 i38)
            let i44 ← pure (i42 || i43)
            match ← ((do
              if i44 then (do
                pure .br45)
              else (do
                throw (.site Io_Writer_writeLocals 48 .panic))) : Zig.CM Tgt Io_Writer_writeLocals Io_Writer_writeExit) with
            | .br45 => (do
              let _i50 ← Zig.callMC (Zig.memcpy 1 1 1 i29.ptr i38 i29.len p1.len)
              let i51 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
              let i52 ← Zig.load (BitVec 64) 8 i51
              let i53 ← pure p1.len
              let i54 ← Zig.add false i52 i53
              let _i55 ← Zig.store (α := BitVec 64) 8 i51 i54
              let i56 ← pure p1.len
              let i57 ← pure ((.ok i56) : Except Zig.ErrName (BitVec 64))
              pure (.ret i57))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      else (do
        pure .br2)) : Zig.CM Tgt Io_Writer_writeLocals Io_Writer_writeExit) with
    | .br2 => (do
      let i60 ← pure p0
      let i61 ← Zig.load (Zig.Ptr) 8 i60
      let i62 ← pure i61
      let i63 ← Zig.load (Zig.Ptr) 8 i62
      let i64 ← pure (← get).local64
      let i65 ← pure i64
      let _i66 ← Zig.store (α := Zig.Slice) 8 i65 p1
      let i67 ← pure (i64)
      let i68 ← pure (⟨i67, (1 : BitVec 64)⟩ : Zig.Slice)
      let i69 ← (Zig.callC (Zig.extCall (Ext.call0 i63 p0 i68 (1 : BitVec 64))))
      pure (.ret i69))
    | e => pure e) : Zig.CM Tgt Io_Writer_writeLocals Io_Writer_writeExit).run' { (default : Io_Writer_writeLocals) with local64 := s64 }
  Zig.free s64
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Writer_write

structure Io_Writer_writeAllLocals where
  index : BitVec 64
  deriving Inhabited

inductive Io_Writer_writeAllExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br19
  | br27
  | br6
  | br4
  | rep5

def Io_Writer_writeAll.again5 : Io_Writer_writeAllExit → Bool
  | .rep5 => true
  | _ => false

def Io_Writer_writeAll.loop5 [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.CM Tgt Io_Writer_writeAllLocals Io_Writer_writeAllExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← pure ((← get).index)
    let i8 ← pure p1.len
    let i9 ← pure (i7)
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      let i13 ← pure ((← get).index)
      let i14 ← pure ((← get).index)
      let i15 ← pure p1.ptr
      let i16 ← Zig.callMC (Zig.ptrProject i15 (·.elem 1 i14))
      let i17 ← pure p1.len
      let i18 ← pure (Zig.le false i14 i17)
      match ← ((do
        if i18 then (do
          pure .br19)
        else (do
          throw (.site Io_Writer_writeAllLocals 22 .outOfBounds))) : Zig.CM Tgt Io_Writer_writeAllLocals Io_Writer_writeAllExit) with
      | .br19 => (do
        let i24 ← Zig.sub false i17 i14 (safe := false)
        let i25 ← pure p1.len
        let i26 ← pure (Zig.le false i17 i25)
        match ← ((do
          if i26 then (do
            pure .br27)
          else (do
            throw (.site Io_Writer_writeAllLocals 30 .outOfBounds))) : Zig.CM Tgt Io_Writer_writeAllLocals Io_Writer_writeAllExit) with
        | .br27 => (do
          let i32 ← Zig.callMC (Zig.checkSliceEnd p1.len i14 i24 0 >>= fun _ => pure (⟨i16, i24⟩ : Zig.Slice))
          let i33 ← Zig.callC (Io_Writer_write p0 i32)
          match i33 with
          | .error _ => (do
            let i35 ← Zig.callRC (Zig.unwrapErr i33)
            let i36 ← pure ((.error i35) : Except Zig.ErrName (Unit))
            pure (.ret i36))
          | .ok v34 => (do
            let i38 ← Zig.add false i13 v34
            let _i39 ← modify (fun s => { s with index := i38 })
            pure .br6))
        | e => pure e)
      | e => pure e)
    else (do
      pure .br4)) : Zig.CM Tgt Io_Writer_writeAllLocals Io_Writer_writeAllExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def Io_Writer_writeAll [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with index := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (Io_Writer_writeAll.loop5 p0 p1) Io_Writer_writeAll.again5) : Zig.CM Tgt Io_Writer_writeAllLocals Io_Writer_writeAllExit) with
    | .br4 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.CM Tgt Io_Writer_writeAllLocals Io_Writer_writeAllExit).run' (default : Io_Writer_writeAllLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Writer_writeAll.loop5 Io_Writer_writeAll

structure writeFlushLocals where
  deriving Inhabited

inductive writeFlushExit where
  | ret (v : Except Zig.ErrName (Unit))

def writeFlush [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i2 ← Zig.callC (Io_Writer_writeAll p0 p1)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure ((.error i4) : Except Zig.ErrName (Unit))
      pure (.ret i5))
    | .ok _v3 => (do
      let i7 ← Zig.callC (Io_Writer_flush p0)
      match i7 with
      | .error _ => (do
        let i9 ← Zig.callRC (Zig.unwrapErr i7)
        let i10 ← pure ((.error i9) : Except Zig.ErrName (Unit))
        pure (.ret i10))
      | .ok _v8 => (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit)))))) : Zig.CM Tgt writeFlushLocals writeFlushExit).run' (default : writeFlushLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] writeFlush

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end EnvWriter16