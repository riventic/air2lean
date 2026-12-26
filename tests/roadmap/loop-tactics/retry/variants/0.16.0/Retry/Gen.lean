-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Retry

structure Node where
  next : Option (Zig.Ptr)
  val : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Node :=
  Zig.Enc.record 16 8 (fun (v : Node) => (v.next, v.val)) (fun t => ({ next := t.1, val := t.2 } : Node)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32))))

inductive Answer where
  | done
  | again
  | full
  deriving Repr, Inhabited, DecidableEq

def Answer.toBits : Answer → BitVec 8
  | .done => (0 : BitVec 8)
  | .again => (1 : BitVec 8)
  | .full => (2 : BitVec 8)

def Answer.tags : Zig.TagTree Answer :=
  (.node (.node .nil 0 .done .nil) 1 .again (.node .nil 2 .full .nil))

def Answer.ofInt? (v : Int) : Option Answer := Zig.TagTree.find? Answer.tags v

def Answer.isNamed (_ : Answer) : Bool := true

instance : Zig.Packed Answer 8 where
  toBits := Answer.toBits
  ofBits b := (Answer.ofInt? (Zig.val false b)).getD default
  valid b := (Answer.ofInt? (Zig.val false b)).isSome

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

structure claimLocals where
  cur : BitVec 64
  deriving Inhabited

inductive claimExit where
  | ret (v : Bool)
  | br12 (v : Bool)
  | br9
  | br22 (v : BitVec 64)
  | rep8

def claim.again8 : claimExit → Bool
  | .rep8 => true
  | _ => false

def claim.loop8 (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : Zig.Ptr) : Zig.CM Tgt claimLocals claimExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i10 ← pure ((← get).cur)
    let i11 ← pure (Zig.gt false i10 p2)
    match ← ((do
      if i11 then (do
        pure (.br12 true))
      else (do
        let i15 ← pure ((← get).cur)
        let i16 ← Zig.sub false p2 i15
        let i17 ← pure (Zig.lt false i16 p1)
        pure (.br12 i17))) : Zig.CM Tgt claimLocals claimExit) with
    | .br12 v12 => (do
      if v12 then (do
        pure (.ret false))
      else (do
        pure .br9))
    | e => pure e) : Zig.CM Tgt claimLocals claimExit) with
  | .br9 => (do
    match ← ((do
      let i23 ← pure ((← get).cur)
      let i24 ← pure ((← get).cur)
      let i25 ← Zig.add false i24 p1
      let i26 ← Zig.cmpxchgC Zig.AtomicOrder.acqRel Zig.AtomicOrder.relaxed 8 p0 i23 i25
      let i27 ← pure ((i26).isSome)
      if i27 then (do
        let i29 ← Zig.optPayload i26
        pure (.br22 i29))
      else (do
        let i31 ← pure ((← get).cur)
        let _i32 ← Zig.store (α := BitVec 64) 8 p3 i31
        pure (.ret true))) : Zig.CM Tgt claimLocals claimExit) with
    | .br22 v22 => (do
      let _i34 ← modify (fun s => { s with cur := v22 })
      pure .rep8)
    | e => pure e)
  | e => pure e

def claim (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i5 ← pure (p0)
    let i6 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.relaxed 8 i5
    let _i7 ← modify (fun s => { s with cur := i6 })
    Zig.loop (claim.loop8 p0 p1 p2 p3) claim.again8) : Zig.CM Tgt claimLocals claimExit).run' (default : claimLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] claim.loop8 claim

structure drainLocals where
  taken : BitVec 64
  cur : BitVec 64
  deriving Inhabited

inductive drainExit where
  | ret (v : BitVec 64)
  | br9
  | br16 (v : BitVec 64)
  | br8
  | rep7

def drain.again7 : drainExit → Bool
  | .rep7 => true
  | _ => false

def drain.loop7 (p0 : Zig.Ptr) : Zig.CM Tgt drainLocals drainExit := do
  Zig.callMC Zig.tick
  match ← ((do
    match ← ((do
      let i10 ← pure ((← get).cur)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        let i13 ← pure ((← get).taken)
        pure (.ret i13))
      else (do
        pure .br9)) : Zig.CM Tgt drainLocals drainExit) with
    | .br9 => (do
      match ← ((do
        let i17 ← pure ((← get).cur)
        let i18 ← pure ((← get).cur)
        let i19 ← Zig.sub false i18 (1 : BitVec 64)
        let i20 ← Zig.cmpxchgC Zig.AtomicOrder.acqRel Zig.AtomicOrder.relaxed 8 p0 i17 i19
        let i21 ← pure ((i20).isSome)
        if i21 then (do
          let i23 ← Zig.optPayload i20
          pure (.br16 i23))
        else (do
          let i25 ← pure ((← get).taken)
          let i26 ← Zig.add false i25 (1 : BitVec 64)
          let _i27 ← modify (fun s => { s with taken := i26 })
          let i28 ← pure ((← get).cur)
          let i29 ← Zig.sub false i28 (1 : BitVec 64)
          let _i30 ← modify (fun s => { s with cur := i29 })
          pure .br8)) : Zig.CM Tgt drainLocals drainExit) with
      | .br16 v16 => (do
        let _i32 ← modify (fun s => { s with cur := v16 })
        pure .br8)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt drainLocals drainExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def drain (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with taken := (0 : BitVec 64) })
    let i4 ← pure (p0)
    let i5 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.relaxed 8 i4
    let _i6 ← modify (fun s => { s with cur := i5 })
    Zig.loop (drain.loop7 p0) drain.again7) : Zig.CM Tgt drainLocals drainExit).run' (default : drainLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] drain.loop7 drain

structure emptyLocals where
  deriving Inhabited

inductive emptyExit where
  | ret
  | br2
  | rep1

def empty.again1 : emptyExit → Bool
  | .rep1 => true
  | _ => false

def empty.loop1 (p0 : Zig.Ptr) : Zig.MM emptyLocals emptyExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i3 ← Zig.load (BitVec 64) 8 p0
    let i4 ← pure (i3 == (0 : BitVec 64))
    if i4 then (do
      pure .ret)
    else (do
      pure .br2)) : Zig.MM emptyLocals emptyExit) with
  | .br2 => (do
    let i8 ← Zig.load (BitVec 64) 8 p0
    let i9 ← Zig.sub false i8 (1 : BitVec 64)
    let _i10 ← Zig.store (α := BitVec 64) 8 p0 i9
    pure .rep1)
  | e => pure e

def empty (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    Zig.loop (empty.loop1 p0) empty.again1) : Zig.MM emptyLocals emptyExit).run' (default : emptyLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] empty.loop1 empty

structure pollLocals where
  deriving Inhabited

inductive pollExit where
  | ret (v : Answer)
  | br3
  | br8

def poll (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Answer) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1 == (0 : BitVec 64))
      if i4 then (do
        pure (.ret Answer.again))
      else (do
        pure .br3)) : Zig.MM pollLocals pollExit) with
    | .br3 => (do
      match ← ((do
        let i9 ← Zig.load (BitVec 64) 8 p0
        let i10 ← Zig.sub false p2 i9
        let i11 ← pure (Zig.lt false i10 p1)
        if i11 then (do
          pure (.ret Answer.full))
        else (do
          pure .br8)) : Zig.MM pollLocals pollExit) with
      | .br8 => (do
        let i15 ← Zig.load (BitVec 64) 8 p0
        let i16 ← Zig.add false i15 p1
        let _i17 ← Zig.store (α := BitVec 64) 8 p0 i16
        pure (.ret Answer.done))
      | e => pure e)
    | e => pure e) : Zig.MM pollLocals pollExit).run' (default : pollLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] poll

structure pushLocals where
  top : Option (Zig.Ptr)
  deriving Inhabited

inductive pushExit where
  | ret
  | br10 (v : Option (Zig.Ptr))
  | rep6

def push.again6 : pushExit → Bool
  | .rep6 => true
  | _ => false

def push.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.CM Tgt pushLocals pushExit := do
  Zig.callMC Zig.tick
  let i7 ← pure p1
  let i8 ← pure ((← get).top)
  let _i9 ← Zig.store (α := Option (Zig.Ptr)) 8 i7 i8
  match ← ((do
    let i11 ← pure ((← get).top)
    let i12 ← pure (some p1)
    let i13 ← Zig.cmpxchgWeakPtrC (α := Option (Zig.Ptr)) Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 8 p0 i11 i12
    let i14 ← pure ((i13).isSome)
    if i14 then (do
      let i16 ← Zig.optPayload i13
      pure (.br10 i16))
    else (do
      pure .ret)) : Zig.CM Tgt pushLocals pushExit) with
  | .br10 v10 => (do
    let _i19 ← modify (fun s => { s with top := v10 })
    pure .rep6)
  | e => pure e

def push (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← Zig.atomicLoadPtrC (Option (Zig.Ptr)) Zig.AtomicOrder.relaxed 8 i3
    let _i5 ← modify (fun s => { s with top := i4 })
    Zig.loop (push.loop6 p0 p1) push.again6) : Zig.CM Tgt pushLocals pushExit).run' (default : pushLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] push.loop6 push

structure takeLocals where
  deriving Inhabited

inductive takeExit where
  | ret (v : Bool)
  | br5
  | rep3

def take.again3 : takeExit → Bool
  | .rep3 => true
  | _ => false

def take.loop3 (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MM takeLocals takeExit := do
  Zig.callM Zig.tick
  let i4 ← Zig.callM (poll p0 p1 p2)
  match ← ((do
    match i4 with
    | .done => (do
      pure (.ret true))
    | .full => (do
      pure (.ret false))
    | .again => (do
      pure .br5)) : Zig.MM takeLocals takeExit) with
  | .br5 => (do
    pure .rep3)
  | e => pure e

def take (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    Zig.loop (take.loop3 p0 p1 p2) take.again3) : Zig.MM takeLocals takeExit).run' (default : takeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] take.loop3 take

structure takeAnyLocals where
  deriving Inhabited

inductive takeAnyExit where
  | ret (v : Bool)
  | br5
  | rep3

def takeAny.again3 : takeAnyExit → Bool
  | .rep3 => true
  | _ => false

def takeAny.loop3 (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MM takeAnyLocals takeAnyExit := do
  Zig.callM Zig.tick
  let i4 ← Zig.callM (poll p0 p1 p2)
  match ← ((do
    match i4 with
    | .done => (do
      pure (.ret true))
    | .full => (do
      pure (.ret false))
    | .again => (do
      pure .br5)) : Zig.MM takeAnyLocals takeAnyExit) with
  | .br5 => (do
    pure .rep3)
  | e => pure e

def takeAny (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    Zig.loop (takeAny.loop3 p0 p1 p2) takeAny.again3) : Zig.MM takeAnyLocals takeAnyExit).run' (default : takeAnyLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] takeAny.loop3 takeAny

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end Retry