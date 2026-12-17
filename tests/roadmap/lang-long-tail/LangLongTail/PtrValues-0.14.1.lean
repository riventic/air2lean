-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace PtrValues

structure Word where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def Word.get_int (u : Word) : Zig.Result (BitVec 64) := Zig.Raw.get (BitVec 64) u.bytes

def Word.modify_int (g : BitVec 64 → BitVec 64) (u : Word) : Word :=
  ⟨Zig.Raw.set u.bytes (g (Zig.Raw.getD (Zig.Raw.get (BitVec 64) u.bytes)))⟩

def Word.get_ptr (u : Word) : Zig.Result (Zig.Ptr) := Zig.Raw.get (Zig.Ptr) u.bytes

def Word.modify_ptr (g : Zig.Ptr → Zig.Ptr) (u : Word) : Word :=
  ⟨Zig.Raw.set u.bytes (g (Zig.Raw.getD (Zig.Raw.get (Zig.Ptr) u.bytes)))⟩

instance : Zig.Enc Word where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure PairWord where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def PairWord.get_int (u : PairWord) : Zig.Result (BitVec 64) := Zig.Raw.get (BitVec 64) u.bytes

def PairWord.modify_int (g : BitVec 64 → BitVec 64) (u : PairWord) : PairWord :=
  ⟨Zig.Raw.set u.bytes (g (Zig.Raw.getD (Zig.Raw.get (BitVec 64) u.bytes)))⟩

def PairWord.get_ptr (u : PairWord) : Zig.Result (Zig.Ptr) := Zig.Raw.get (Zig.Ptr) u.bytes

def PairWord.modify_ptr (g : Zig.Ptr → Zig.Ptr) (u : PairWord) : PairWord :=
  ⟨Zig.Raw.set u.bytes (g (Zig.Raw.getD (Zig.Raw.get (Zig.Ptr) u.bytes)))⟩

instance : Zig.Enc PairWord where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure Pair where
  a : BitVec 32
  b : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pair where
  size := 8
  align := 4
  encode v := Zig.Enc.fields 8 [(0, Zig.Enc.encode v.a), (4, Zig.Enc.encode v.b)]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 0, b := ← Zig.Enc.decodeAt bs 4 }

structure OptWord where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def OptWord.get_int (u : OptWord) : Zig.Result (BitVec 64) := Zig.Raw.get (BitVec 64) u.bytes

def OptWord.modify_int (g : BitVec 64 → BitVec 64) (u : OptWord) : OptWord :=
  ⟨Zig.Raw.set u.bytes (g (Zig.Raw.getD (Zig.Raw.get (BitVec 64) u.bytes)))⟩

def OptWord.get_ptr (u : OptWord) : Zig.Result (Option (Zig.Ptr)) := Zig.Raw.get (Option (Zig.Ptr)) u.bytes

def OptWord.modify_ptr (g : Option (Zig.Ptr) → Option (Zig.Ptr)) (u : OptWord) : OptWord :=
  ⟨Zig.Raw.set u.bytes (g (Zig.Raw.getD (Zig.Raw.get (Option (Zig.Ptr)) u.bytes)))⟩

instance : Zig.Enc OptWord where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

inductive WordTag where
  | int
  | ptr
  deriving Repr, Inhabited, DecidableEq

def WordTag.toBits : WordTag → BitVec 1
  | .int => (0 : BitVec 1)
  | .ptr => (1 : BitVec 1)

def WordTag.ofInt? (v : Int) : Option WordTag :=
  if v = 0 then Option.some .int else if v = 1 then Option.some .ptr else Option.none

def WordTag.isNamed (_ : WordTag) : Bool := true

instance : Zig.Packed WordTag 1 where
  toBits := WordTag.toBits
  ofBits b := (WordTag.ofInt? (Zig.val false b)).getD default
  valid b := (WordTag.ofInt? (Zig.val false b)).isSome

inductive PairWordTag where
  | int
  | ptr
  deriving Repr, Inhabited, DecidableEq

def PairWordTag.toBits : PairWordTag → BitVec 1
  | .int => (0 : BitVec 1)
  | .ptr => (1 : BitVec 1)

def PairWordTag.ofInt? (v : Int) : Option PairWordTag :=
  if v = 0 then Option.some .int else if v = 1 then Option.some .ptr else Option.none

def PairWordTag.isNamed (_ : PairWordTag) : Bool := true

instance : Zig.Packed PairWordTag 1 where
  toBits := PairWordTag.toBits
  ofBits b := (PairWordTag.ofInt? (Zig.val false b)).getD default
  valid b := (PairWordTag.ofInt? (Zig.val false b)).isSome

inductive OptWordTag where
  | int
  | ptr
  deriving Repr, Inhabited, DecidableEq

def OptWordTag.toBits : OptWordTag → BitVec 1
  | .int => (0 : BitVec 1)
  | .ptr => (1 : BitVec 1)

def OptWordTag.ofInt? (v : Int) : Option OptWordTag :=
  if v = 0 then Option.some .int else if v = 1 then Option.some .ptr else Option.none

def OptWordTag.isNamed (_ : OptWordTag) : Bool := true

instance : Zig.Packed OptWordTag 1 where
  toBits := OptWordTag.toBits
  ofBits b := (OptWordTag.ofInt? (Zig.val false b)).getD default
  valid b := (OptWordTag.ofInt? (Zig.val false b)).isSome

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure addrOfOptUnionLocals where
  local1 : OptWord
  deriving Inhabited

inductive addrOfOptUnionExit where
  | ret (v : BitVec 64)

def addrOfOptUnion (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with local1 := (OptWord.modify_int (fun _ => p0) s.local1) })
    let i6 ← pure ((← get).local1)
    let i7 ← Zig.callR (OptWord.get_ptr i6)
    let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr i7)))
    pure (.ret i8)) : Zig.MM addrOfOptUnionLocals addrOfOptUnionExit).run' (default : addrOfOptUnionLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] addrOfOptUnion

structure addrOfUnionLocals where
  local1 : Word
  deriving Inhabited

inductive addrOfUnionExit where
  | ret (v : BitVec 64)

def addrOfUnion (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with local1 := (Word.modify_int (fun _ => p0) s.local1) })
    let i6 ← pure ((← get).local1)
    let i7 ← Zig.callR (Word.get_ptr i6)
    let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i7)))
    pure (.ret i8)) : Zig.MM addrOfUnionLocals addrOfUnionExit).run' (default : addrOfUnionLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] addrOfUnion

structure addrOfVarUnionLocals where
  w : Word
  deriving Inhabited

inductive addrOfVarUnionExit where
  | ret (v : BitVec 64)

def addrOfVarUnion (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with w := (Word.modify_int (fun _ => p0) s.w) })
    let i5 ← pure ((← get).w)
    let i6 ← Zig.callR (Word.get_ptr i5)
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i6)))
    pure (.ret i7)) : Zig.MM addrOfVarUnionLocals addrOfVarUnionExit).run' (default : addrOfVarUnionLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] addrOfVarUnion

structure itemDistanceLocals where
  deriving Inhabited

inductive itemDistanceExit where
  | ret (v : BitVec 64)

def itemDistance (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.elem 4 (1 : BitVec 64)))
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i1)))
    let i3 ← pure p0
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i3)))
    let i5 ← Zig.sub false i2 i4
    pure (.ret i5)) : Zig.MM itemDistanceLocals itemDistanceExit).run' (default : itemDistanceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] itemDistance

structure callItemDistanceLocals where
  local1 : Zig.Ptr
  deriving Inhabited

inductive callItemDistanceExit where
  | ret (v : BitVec 64)

def callItemDistance (p0 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 8 4
  let e ← ((do
    let i1 ← pure (← get).local1
    let i2 ← pure i1
    Zig.store (α := BitVec 32) 4 i2 p0
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (1 : BitVec 64)))
    let i5 ← pure (Zig.addWrap p0 (1 : BitVec 32))
    Zig.store (α := BitVec 32) 4 i4 i5
    let i7 ← pure (i1)
    let i8 ← Zig.callM (itemDistance i7)
    pure (.ret i8)) : Zig.MM callItemDistanceLocals callItemDistanceExit).run' { (default : callItemDistanceLocals) with local1 := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] callItemDistance

structure distinctLocalsLocals where
  a : Zig.Ptr
  b : Zig.Ptr
  deriving Inhabited

inductive distinctLocalsExit where
  | ret (v : Bool)

def distinctLocals  : Zig.MemM (Bool) := do
  let s0 ← Zig.allocStack 4 4
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).a
    Zig.store (α := BitVec 32) 4 i0 (1 : BitVec 32)
    let i2 ← pure (← get).b
    Zig.store (α := BitVec 32) 4 i2 (2 : BitVec 32)
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i0)))
    let i5 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    let i6 ← pure (i4)
    let i7 ← pure (i5)
    let i8 ← pure (i6 != i7)
    pure (.ret i8)) : Zig.MM distinctLocalsLocals distinctLocalsExit).run' { (default : distinctLocalsLocals) with a := s0, b := s2 }
  Zig.free s2
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] distinctLocals

structure fieldAddrOfUnionLocals where
  local1 : PairWord
  deriving Inhabited

inductive fieldAddrOfUnionExit where
  | ret (v : BitVec 64)

def fieldAddrOfUnion (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with local1 := (PairWord.modify_int (fun _ => p0) s.local1) })
    let i7 ← pure ((← Zig.callR (PairWord.get_ptr (← get).local1)))
    let i8 ← Zig.callM (Zig.ptrProject i7 (·.add 4))
    let i9 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i8)))
    pure (.ret i9)) : Zig.MM fieldAddrOfUnionLocals fieldAddrOfUnionExit).run' (default : fieldAddrOfUnionLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] fieldAddrOfUnion

structure fieldDistanceLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive fieldDistanceExit where
  | ret (v : BitVec 64)

def fieldDistance  : Zig.MemM (BitVec 64) := do
  let s0 ← Zig.allocStack 8 4
  let e ← ((do
    let i0 ← pure (← get).s
    Zig.store (α := Pair) 4 i0 ({ a := (1 : BitVec 32), b := (2 : BitVec 32) } : Pair)
    let i2 ← Zig.callM (Zig.ptrProject i0 (·.add 4))
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    let i4 ← pure i0
    let i5 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i4)))
    let i6 ← Zig.sub false i3 i5
    pure (.ret i6)) : Zig.MM fieldDistanceLocals fieldDistanceExit).run' { (default : fieldDistanceLocals) with s := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] fieldDistance

structure loadThroughUnionLocals where
  local1 : Word
  deriving Inhabited

inductive loadThroughUnionExit where
  | ret (v : BitVec 32)

def loadThroughUnion (p0 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    modify (fun s => { s with local1 := (Word.modify_int (fun _ => p0) s.local1) })
    let i6 ← pure ((← get).local1)
    let i7 ← Zig.callR (Word.get_ptr i6)
    let i8 ← Zig.load (BitVec 32) 4 i7
    pure (.ret i8)) : Zig.MM loadThroughUnionLocals loadThroughUnionExit).run' (default : loadThroughUnionLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] loadThroughUnion

structure selfEqualLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive selfEqualExit where
  | ret (v : Bool)

def selfEqual  : Zig.MemM (Bool) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).a
    Zig.store (α := BitVec 32) 4 i0 (1 : BitVec 32)
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i0)))
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i0)))
    let i4 ← pure (i2)
    let i5 ← pure (i3)
    let i6 ← pure (i4 == i5)
    pure (.ret i6)) : Zig.MM selfEqualLocals selfEqualExit).run' { (default : selfEqualLocals) with a := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] selfEqual

structure storeThroughUnionLocals where
  local1 : Word
  deriving Inhabited

inductive storeThroughUnionExit where
  | ret

def storeThroughUnion (p0 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    modify (fun s => { s with local1 := (Word.modify_int (fun _ => p0) s.local1) })
    let i6 ← pure ((← get).local1)
    let i7 ← Zig.callR (Word.get_ptr i6)
    Zig.store (α := BitVec 32) 4 i7 (5 : BitVec 32)
    pure .ret) : Zig.MM storeThroughUnionLocals storeThroughUnionExit).run' (default : storeThroughUnionLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] storeThroughUnion

structure unionIntOnlyLocals where
  w : Word
  deriving Inhabited

inductive unionIntOnlyExit where
  | ret (v : BitVec 64)

def unionIntOnly (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with w := (Word.modify_int (fun _ => p0) s.w) })
    let i6 ← pure ((← Zig.call (Word.get_int (← get).w)))
    let i7 ← pure (Zig.addWrap i6 (1 : BitVec 64))
    modify (fun s => { s with w := (Word.modify_int (fun _ => i7) s.w) })
    let i9 ← pure ((← get).w)
    let i10 ← Zig.call (Word.get_int i9)
    pure (.ret i10)) : Zig.M unionIntOnlyLocals unionIntOnlyExit).run' (default : unionIntOnlyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionIntOnly

structure unionPtrEqLocals where
  local2 : Word
  local7 : Word
  deriving Inhabited

inductive unionPtrEqExit where
  | ret (v : Bool)

def unionPtrEq (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    modify (fun s => { s with local2 := (Word.modify_int (fun _ => p0) s.local2) })
    modify (fun s => { s with local7 := (Word.modify_int (fun _ => p1) s.local7) })
    let i12 ← pure ((← get).local2)
    let i13 ← Zig.callR (Word.get_ptr i12)
    let i14 ← pure ((← get).local7)
    let i15 ← Zig.callR (Word.get_ptr i14)
    let i16 ← Zig.callM (Zig.ptrEqAddr i13 i15)
    pure (.ret i16)) : Zig.MM unionPtrEqLocals unionPtrEqExit).run' (default : unionPtrEqLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionPtrEq

structure unionRoundTripLocals where
  a : Zig.Ptr
  local3 : Word
  deriving Inhabited

inductive unionRoundTripExit where
  | ret (v : BitVec 32)

def unionRoundTrip (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).a
    Zig.store (α := BitVec 32) 4 i1 p0
    modify (fun s => { s with local3 := (Word.modify_ptr (fun _ => i1) s.local3) })
    let i8 ← pure ((← get).local3)
    let i9 ← Zig.callR (Word.get_ptr i8)
    let i10 ← Zig.load (BitVec 32) 4 i9
    pure (.ret i10)) : Zig.MM unionRoundTripLocals unionRoundTripExit).run' { (default : unionRoundTripLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unionRoundTrip

end PtrValues