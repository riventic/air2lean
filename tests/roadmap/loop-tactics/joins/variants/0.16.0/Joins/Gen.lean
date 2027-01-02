-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Joins

structure Node where
  next : Option (Zig.Ptr)
  val : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Node :=
  Zig.Enc.record 16 8 (fun (v : Node) => (v.next, v.val)) (fun t => ({ next := t.1, val := t.2 } : Node)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

structure clipLocals where
  v : BitVec 32
  cut : Bool
  deriving Inhabited

inductive clipExit where
  | ret (v : BitVec 32)
  | br7
  | br15
  | br21
  | br30

def clip (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i3 ← Zig.load (BitVec 32) 4 p0
    let _i4 ← modify (fun s => { s with v := i3 })
    let _i6 ← modify (fun s => { s with cut := false })
    match ← ((do
      let i8 ← pure ((← get).v)
      let i9 ← pure (Zig.gt false i8 p1)
      if i9 then (do
        let _i11 ← modify (fun s => { s with v := p1 })
        let _i12 ← modify (fun s => { s with cut := true })
        pure .br7)
      else (do
        pure .br7)) : Zig.MM clipLocals clipExit) with
    | .br7 => (do
      match ← ((do
        let i16 ← pure ((← get).cut)
        if i16 then (do
          let i18 ← pure ((← get).v)
          let _i19 ← Zig.store (α := BitVec 32) 4 p0 i18
          pure .br15)
        else (do
          match ← ((do
            let i22 ← pure ((← get).v)
            let i23 ← pure (i22 == (0 : BitVec 32))
            if i23 then (do
              let _i25 ← modify (fun s => { s with v := p1 })
              let _i26 ← Zig.store (α := BitVec 32) 4 p0 p1
              pure .br21)
            else (do
              pure .br21)) : Zig.MM clipLocals clipExit) with
          | .br21 => (do
            pure .br15)
          | e => pure e)) : Zig.MM clipLocals clipExit) with
      | .br15 => (do
        match ← ((do
          let i31 ← pure ((← get).v)
          let i32 ← pure (i31 == p1)
          if i32 then (do
            pure (.ret (0 : BitVec 32)))
          else (do
            pure .br30)) : Zig.MM clipLocals clipExit) with
        | .br30 => (do
          let i36 ← pure ((← get).v)
          let i37 ← Zig.sub false p1 i36
          pure (.ret i37))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM clipLocals clipExit).run' (default : clipLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] clip

structure markLocals where
  marks : BitVec 32
  deriving Inhabited

inductive markExit where
  | ret (v : Bool)
  | br8
  | br5
  | br20

def mark (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with marks := (0 : BitVec 32) })
    match ← ((do
      let i6 ← pure (p2 != (0 : BitVec 32))
      if i6 then (do
        match ← ((do
          let i9 ← Zig.load (Option (Zig.Ptr)) 8 p0
          let i10 ← Zig.callR (Zig.optPtrIsSome i9)
          if i10 then (do
            let i12 ← Zig.optPayload i9
            let i13 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
            let _i14 ← Zig.store (α := BitVec 32) 4 i13 p2
            let _i15 ← modify (fun s => { s with marks := (1 : BitVec 32) })
            pure .br8)
          else (do
            pure .br8)) : Zig.MM markLocals markExit) with
        | .br8 => (do
          pure .br5)
        | e => pure e)
      else (do
        pure .br5)) : Zig.MM markLocals markExit) with
    | .br5 => (do
      match ← ((do
        let i21 ← pure ((← get).marks)
        let i22 ← pure (i21 == (0 : BitVec 32))
        if i22 then (do
          pure (.ret false))
        else (do
          pure .br20)) : Zig.MM markLocals markExit) with
      | .br20 => (do
        let i26 ← Zig.load (BitVec 32) 4 p1
        let i27 ← pure ((← get).marks)
        let i28 ← pure (Zig.addWrap i26 i27)
        let _i29 ← Zig.store (α := BitVec 32) 4 p1 i28
        pure (.ret true))
      | e => pure e)
    | e => pure e) : Zig.MM markLocals markExit).run' (default : markLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mark

structure reserveLocals where
  cur : BitVec 64
  want : BitVec 64
  deriving Inhabited

inductive reserveExit where
  | ret (v : Bool)
  | br11
  | br21
  | br27 (v : BitVec 64)
  | br8
  | rep7

def reserve.again7 : reserveExit → Bool
  | .rep7 => true
  | _ => false

def reserve.loop7 (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.CM Tgt reserveLocals reserveExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let _i10 ← modify (fun s => { s with want := p1 })
    match ← ((do
      let i12 ← pure ((← get).cur)
      let i13 ← Zig.sub false p2 i12
      let i14 ← pure (Zig.lt false i13 p1)
      if i14 then (do
        let i16 ← pure ((← get).cur)
        let i17 ← Zig.sub false p2 i16
        let _i18 ← modify (fun s => { s with want := i17 })
        pure .br11)
      else (do
        pure .br11)) : Zig.CM Tgt reserveLocals reserveExit) with
    | .br11 => (do
      match ← ((do
        let i22 ← pure ((← get).want)
        let i23 ← pure (i22 == (0 : BitVec 64))
        if i23 then (do
          pure (.ret false))
        else (do
          pure .br21)) : Zig.CM Tgt reserveLocals reserveExit) with
      | .br21 => (do
        match ← ((do
          let i28 ← pure ((← get).cur)
          let i29 ← pure ((← get).cur)
          let i30 ← pure ((← get).want)
          let i31 ← Zig.add false i29 i30
          let i32 ← Zig.cmpxchgWeakC Zig.AtomicOrder.acqRel Zig.AtomicOrder.relaxed 8 p0 i28 i31
          let i33 ← pure ((i32).isSome)
          if i33 then (do
            let i35 ← Zig.optPayload i32
            pure (.br27 i35))
          else (do
            pure (.ret true))) : Zig.CM Tgt reserveLocals reserveExit) with
        | .br27 v27 => (do
          let _i38 ← modify (fun s => { s with cur := v27 })
          pure .br8)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt reserveLocals reserveExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def reserve (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i4 ← pure (p0)
    let i5 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.relaxed 8 i4
    let _i6 ← modify (fun s => { s with cur := i5 })
    Zig.loop (reserve.loop7 p0 p1 p2) reserve.again7) : Zig.CM Tgt reserveLocals reserveExit).run' (default : reserveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] reserve.loop7 reserve

structure takeLocals where
  node : Option (Zig.Ptr)
  deriving Inhabited

inductive takeExit where
  | ret (v : Option (Zig.Ptr))
  | br9
  | br4
  | br21

def take (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with node := none })
    match ← ((do
      let i5 ← pure (p1 != (0 : BitVec 32))
      if i5 then (do
        let i7 ← Zig.load (Option (Zig.Ptr)) 8 p0
        let _i8 ← modify (fun s => { s with node := i7 })
        match ← ((do
          let i10 ← pure ((← get).node)
          let i11 ← Zig.callR (Zig.optPtrIsSome i10)
          if i11 then (do
            let i13 ← Zig.optPayload i10
            let i14 ← pure i13
            let i15 ← Zig.load (Option (Zig.Ptr)) 8 i14
            let _i16 ← Zig.store (α := Option (Zig.Ptr)) 8 p0 i15
            pure .br9)
          else (do
            pure .br9)) : Zig.MM takeLocals takeExit) with
        | .br9 => (do
          pure .br4)
        | e => pure e)
      else (do
        pure .br4)) : Zig.MM takeLocals takeExit) with
    | .br4 => (do
      match ← ((do
        let i22 ← pure ((← get).node)
        let i23 ← Zig.callR (Zig.optPtrIsSome i22)
        if i23 then (do
          let i25 ← Zig.optPayload i22
          let i26 ← Zig.callM (Zig.ptrProject i25 (·.add 8))
          let _i27 ← Zig.store (α := BitVec 32) 4 i26 p1
          pure .br21)
        else (do
          pure .br21)) : Zig.MM takeLocals takeExit) with
      | .br21 => (do
        let i30 ← pure ((← get).node)
        pure (.ret i30))
      | e => pure e)
    | e => pure e) : Zig.MM takeLocals takeExit).run' (default : takeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] take

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end Joins