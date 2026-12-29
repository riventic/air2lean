-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace PtrBytes

structure Word where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def Word.get_int (u : Word) : Zig.Result (BitVec 64) := Zig.Raw.get (BitVec 64) u.bytes

def Word.set_int (v : BitVec 64) (u : Word) : Word :=
  ⟨Zig.Raw.set u.bytes v⟩

def Word.get_ptr (u : Word) : Zig.Result (Zig.Ptr) := Zig.Raw.get (Zig.Ptr) u.bytes

def Word.set_ptr (v : Zig.Ptr) (u : Word) : Word :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc Word where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure Holder where
  tag : BitVec 64
  p : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Holder :=
  Zig.Enc.record 16 8 (fun (v : Holder) => (v.tag, v.p)) (fun t => ({ tag := t.1, p := t.2 } : Holder)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

structure allowzero32Locals where
  deriving Inhabited

inductive allowzero32Exit where
  | ret (v : BitVec 64)

def allowzero32 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 i1)
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM allowzero32Locals allowzero32Exit).run' (default : allowzero32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] allowzero32

structure arrayItemLocals where
  local3 : Zig.Ptr
  deriving Inhabited

inductive arrayItemExit where
  | ret (v : BitVec 64)

def arrayItem (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let s3 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Vector (Zig.Ptr) 2) 8 i1
    let i3 ← pure (← get).local3
    let _i4 ← Zig.store (α := Vector (Zig.Ptr) 2) 8 i3 i2
    let i5 ← pure (i3)
    let i6 ← Zig.callM (Zig.load (Zig.Ptr) 8 (i5.elem 8 (1 : BitVec 64)))
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i6)))
    pure (.ret i7)) : Zig.MM arrayItemLocals arrayItemExit).run' { (default : arrayItemLocals) with local3 := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v

attribute [zig_run] arrayItem

structure atomic32Locals where
  deriving Inhabited

inductive atomic32Exit where
  | ret (v : BitVec 64)

def atomic32 (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.atomicLoadPtrC (Zig.Ptr) Zig.AtomicOrder.seqCst 8 i1
    let i3 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.CM Tgt atomic32Locals atomic32Exit).run' (default : atomic32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] atomic32

structure cPtr32Locals where
  deriving Inhabited

inductive cPtr32Exit where
  | ret (v : BitVec 64)

def cPtr32 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 i1)
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM cPtr32Locals cPtr32Exit).run' (default : cPtr32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] cPtr32

structure fnPtrLocals where
  deriving Inhabited

inductive fnPtrExit where
  | ret (v : BitVec 64)

def fnPtr (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM fnPtrLocals fnPtrExit).run' (default : fnPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] fnPtr

structure fromBytesLocals where
  p : Zig.Ptr
  deriving Inhabited

inductive fromBytesExit where
  | ret (v : BitVec 64)
  | br11

def fromBytes (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).p
    let _i2 ← Zig.storeUndef (Zig.Ptr) 8 i1
    let i3 ← pure (i1)
    let i4 ← pure (i3)
    let i5 ← pure (p0)
    let i6 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (8 : BitVec 64)))
    let i7 ← Zig.callM (Zig.ptrProject i4 (·.elem 1 (8 : BitVec 64)))
    let i8 ← Zig.callM (Zig.ptrLe i6 i4)
    let i9 ← Zig.callM (Zig.ptrLe i7 p0)
    let i10 ← pure (i8 || i9)
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site fromBytesLocals 14 .panic))) : Zig.MM fromBytesLocals fromBytesExit) with
    | .br11 => (do
      let _i16 ← Zig.callM (Zig.memcpy 1 1 1 i3 p0 (8 : BitVec 64) (8 : BitVec 64))
      let i17 ← Zig.load (Zig.Ptr) 8 i1
      let i18 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i17)))
      pure (.ret i18))
    | e => pure e) : Zig.MM fromBytesLocals fromBytesExit).run' { (default : fromBytesLocals) with p := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fromBytes

structure isZeroLocals where
  deriving Inhabited

inductive isZeroExit where
  | ret (v : Bool)

def isZero (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i2 ← pure (i1)
    let i3 ← pure (i2 == (0 : BitVec 64))
    pure (.ret i3)) : Zig.MM isZeroLocals isZeroExit).run' (default : isZeroLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] isZero

structure lowLocals where
  deriving Inhabited

inductive lowExit where
  | ret (v : BitVec 64)

def low (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i2 ← pure (i1 &&& (3 : BitVec 64))
    pure (.ret i2)) : Zig.MM lowLocals lowExit).run' (default : lowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] low

structure many64Locals where
  deriving Inhabited

inductive many64Exit where
  | ret (v : BitVec 64)

def many64 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM many64Locals many64Exit).run' (default : many64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] many64

structure one32Locals where
  deriving Inhabited

inductive one32Exit where
  | ret (v : BitVec 64)

def one32 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM one32Locals one32Exit).run' (default : one32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] one32

structure one8Locals where
  deriving Inhabited

inductive one8Exit where
  | ret (v : BitVec 64)

def one8 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM one8Locals one8Exit).run' (default : one8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] one8

structure optional32Locals where
  deriving Inhabited

inductive optional32Exit where
  | ret (v : BitVec 64)
  | br2 (v : BitVec 64)

def optional32 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    match ← ((do
      let i3 ← Zig.load (Option (Zig.Ptr)) 8 i1
      let i4 ← Zig.callR (Zig.optPtrIsSome i3)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i6)))
        pure (.br2 i7))
      else (do
        pure (.br2 (7 : BitVec 64)))) : Zig.MM optional32Locals optional32Exit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.MM optional32Locals optional32Exit).run' (default : optional32Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optional32

structure probeLocals where
  deriving Inhabited

inductive probeExit where
  | ret (v : Bool)

def probe (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callM (isZero i2)
    pure (.ret i3)) : Zig.MM probeLocals probeExit).run' (default : probeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] probe

structure probeAlignLocals where
  deriving Inhabited

inductive probeAlignExit where
  | ret (v : BitVec 64)

def probeAlign (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callM (low i2)
    pure (.ret i3)) : Zig.MM probeAlignLocals probeAlignExit).run' (default : probeAlignLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] probeAlign

structure punnedLocals where
  w : Zig.Ptr
  deriving Inhabited

inductive punnedExit where
  | ret (v : Bool)

def punned (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).w
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let _i3 ← Zig.store (α := BitVec 64) 8 i1 i2
    let i4 ← pure (i1)
    let i5 ← Zig.load (Zig.Ptr) 8 i4
    let i6 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i5)))
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i8 ← pure (i6)
    let i9 ← pure (i7)
    let i10 ← pure (i8 == i9)
    pure (.ret i10)) : Zig.MM punnedLocals punnedExit).run' { (default : punnedLocals) with w := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] punned

structure roundTripLocals where
  slot : Zig.Ptr
  deriving Inhabited

inductive roundTripExit where
  | ret (v : BitVec 64)

def roundTrip (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).slot
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Ptr) 8 i2 p0
    let i4 ← Zig.callM (Zig.load (Zig.Ptr) 8 (i1.elem 8 (0 : BitVec 64)))
    let i5 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i4)))
    pure (.ret i5)) : Zig.MM roundTripLocals roundTripExit).run' { (default : roundTripLocals) with slot := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] roundTrip

structure sentinel16Locals where
  deriving Inhabited

inductive sentinel16Exit where
  | ret (v : BitVec 64)

def sentinel16 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Zig.Ptr) 8 i1
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM sentinel16Locals sentinel16Exit).run' (default : sentinel16Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] sentinel16

structure slicePtrLocals where
  deriving Inhabited

inductive slicePtrExit where
  | ret (v : BitVec 64)

def slicePtr (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure i1
    let i3 ← Zig.load (Zig.Ptr) 8 i2
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i3)))
    pure (.ret i4)) : Zig.MM slicePtrLocals slicePtrExit).run' (default : slicePtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] slicePtr

structure structFieldLocals where
  deriving Inhabited

inductive structFieldExit where
  | ret (v : BitVec 64)

def structField (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (Holder) 8 i1
    let i3 ← pure ((i2).p)
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i3)))
    pure (.ret i4)) : Zig.MM structFieldLocals structFieldExit).run' (default : structFieldLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] structField

structure unionFieldLocals where
  w : Word
  deriving Inhabited

inductive unionFieldExit where
  | ret (v : BitVec 64)

def unionField (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i3 ← Zig.load (BitVec 64) 8 p0
    let _i4 ← modify (fun s => { s with w := (Word.set_int (i3) s.w) })
    let i6 ← pure ((← Zig.callR (Word.get_ptr (← get).w)))
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i6)))
    pure (.ret i7)) : Zig.MM unionFieldLocals unionFieldExit).run' (default : unionFieldLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionField

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end PtrBytes