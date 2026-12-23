-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace EncExactness.V0_17_1

structure E24 where
  bits : BitVec 24
  deriving Repr, Inhabited, DecidableEq

def E24.a : E24 := ⟨(5 : BitVec 24)⟩
def E24.b : E24 := ⟨(8388608 : BitVec 24)⟩

def E24.toBits (e : E24) : BitVec 24 := e.bits

def E24.ofInt? (v : Int) : Option E24 :=
  if 0 ≤ v ∧ v ≤ 16777215 then Option.some ⟨BitVec.ofInt 24 v⟩ else Option.none

def E24.tags : Zig.TagTree E24 :=
  (.node (.node .nil 5 .a .nil) 8388608 .b .nil)

def E24.isNamed (e : E24) : Bool :=
  (Zig.TagTree.find? E24.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed E24 24 where
  toBits := E24.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc E24 where
  size := 4
  align := 4
  encode v := (Zig.intEncExt .little false 24).encode v.toBits
  decode bs := do
    let b : BitVec 24 ← (Zig.intEncExt .little false 24).decode bs
    pure ⟨b⟩

structure Bit0 where
  b : Bool
  rest : BitVec 7
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Bit0 8 where
  toBits v := ((Zig.Packed.toBits v.b).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.rest).setWidth 8 <<< 1)
  ofBits b := { b := Zig.Packed.get b 0, rest := Zig.Packed.get b 1 }

instance : Zig.Enc Bit0 where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: enc_exactness.w16
  (Zig.Enc.encode ((0 : BitVec 16) : BitVec 16), 2, .global),
  -- 1: enc_exactness.flag
  (Zig.Enc.encode (false : Bool), 1, .global),
  -- 2: enc_exactness.w8
  (Zig.Enc.encode ((0 : BitVec 8) : BitVec 8), 1, .global),
  -- 3: enc_exactness.w32
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

structure boolByteLocals where
  deriving Inhabited

inductive boolByteExit where
  | ret (v : BitVec 8)

def boolByte (p0 : Bool) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 16) 2 (⟨some 0, 0⟩ : Zig.Ptr) (65535 : BitVec 16)
    let _i2 ← Zig.store (α := Bool) 1 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let i3 ← Zig.load (BitVec 16) 2 (⟨some 0, 0⟩ : Zig.Ptr)
    let i4 ← pure (Zig.trunc 8 i3)
    pure (.ret i4)) : Zig.MM boolByteLocals boolByteExit).run' (default : boolByteLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolByte

structure boolOfAtomicBoolLocals where
  deriving Inhabited

inductive boolOfAtomicBoolExit where
  | ret (v : BitVec 8)

def boolOfAtomicBool (p0 : Bool) : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreAsC Zig.AtomicOrder.release 1 (⟨some 1, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (Bool) 1 (⟨some 1, 0⟩ : Zig.Ptr)
    let i3 ← pure (if i2 then 1 else 0 : BitVec 1)
    let i4 ← Zig.intCast false false 8 i3 (safe := false)
    pure (.ret i4)) : Zig.CM Tgt boolOfAtomicBoolLocals boolOfAtomicBoolExit).run' (default : boolOfAtomicBoolLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolOfAtomicBool

structure boolOfAtomicU8Locals where
  deriving Inhabited

inductive boolOfAtomicU8Exit where
  | ret (v : BitVec 8)

def boolOfAtomicU8 (p0 : BitVec 8) : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreC Zig.AtomicOrder.release 1 (⟨some 2, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (Bool) 1 (⟨some 2, 0⟩ : Zig.Ptr)
    let i3 ← pure (if i2 then 1 else 0 : BitVec 1)
    let i4 ← Zig.intCast false false 8 i3 (safe := false)
    pure (.ret i4)) : Zig.CM Tgt boolOfAtomicU8Locals boolOfAtomicU8Exit).run' (default : boolOfAtomicU8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolOfAtomicU8

structure boolOfBitStoreLocals where
  p : Zig.Ptr
  deriving Inhabited

inductive boolOfBitStoreExit where
  | ret (v : BitVec 8)

def boolOfBitStore (p0 : Bool) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).p
    let _i2 ← Zig.storeUndef (Bit0) 1 i1
    let i3 ← pure i1
    let _i4 ← Zig.storeBits (α := Bool) 1 1 0 i3 p0
    let i5 ← pure (i1)
    let i6 ← Zig.load (Bool) 1 i5
    let i7 ← pure (if i6 then 1 else 0 : BitVec 1)
    let i8 ← Zig.intCast false false 8 i7 (safe := false)
    pure (.ret i8)) : Zig.MM boolOfBitStoreLocals boolOfBitStoreExit).run' { (default : boolOfBitStoreLocals) with p := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] boolOfBitStore

structure boolOfMemsetLocals where
  buf : Zig.Ptr
  deriving Inhabited

inductive boolOfMemsetExit where
  | ret (v : BitVec 8)

def boolOfMemset (p0 : BitVec 8) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 4 1
  let e ← ((do
    let i1 ← pure (← get).buf
    let _i2 ← Zig.storeUndef (Vector (BitVec 8) 4) 1 i1
    let _i3 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i1 (4 : BitVec 64) (some p0))
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
    let i5 ← pure (i4)
    let i6 ← Zig.load (Bool) 1 i5
    let i7 ← pure (if i6 then 1 else 0 : BitVec 1)
    let i8 ← Zig.intCast false false 8 i7 (safe := false)
    pure (.ret i8)) : Zig.MM boolOfMemsetLocals boolOfMemsetExit).run' { (default : boolOfMemsetLocals) with buf := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] boolOfMemset

structure boolOfU8Locals where
  deriving Inhabited

inductive boolOfU8Exit where
  | ret (v : BitVec 8)

def boolOfU8 (p0 : BitVec 8) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 8) 1 (⟨some 2, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (Bool) 1 (⟨some 2, 0⟩ : Zig.Ptr)
    let i3 ← pure (if i2 then 1 else 0 : BitVec 1)
    let i4 ← Zig.intCast false false 8 i3 (safe := false)
    pure (.ret i4)) : Zig.MM boolOfU8Locals boolOfU8Exit).run' (default : boolOfU8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolOfU8

structure boolRoundTripLocals where
  deriving Inhabited

inductive boolRoundTripExit where
  | ret (v : BitVec 8)

def boolRoundTrip (p0 : Bool) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let _i1 ← Zig.store (α := Bool) 1 (⟨some 1, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (Bool) 1 (⟨some 1, 0⟩ : Zig.Ptr)
    let i3 ← pure (if i2 then 1 else 0 : BitVec 1)
    let i4 ← Zig.intCast false false 8 i3 (safe := false)
    pure (.ret i4)) : Zig.MM boolRoundTripLocals boolRoundTripExit).run' (default : boolRoundTripLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] boolRoundTrip

structure e24SetPadLocals where
  deriving Inhabited

inductive e24SetPadExit where
  | ret (v : BitVec 32)

def e24SetPad (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (E24) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    let i3 ← pure (E24.toBits i2)
    let i4 ← Zig.intCast false false 32 i3 (safe := false)
    pure (.ret i4)) : Zig.MM e24SetPadLocals e24SetPadExit).run' (default : e24SetPadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] e24SetPad

structure i10StoreBytesLocals where
  deriving Inhabited

inductive i10StoreBytesExit where
  | ret (v : BitVec 16)

def i10StoreBytes (p0 : BitVec 10) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 16) 2 (⟨some 0, 0⟩ : Zig.Ptr) (65535 : BitVec 16)
    let _i2 ← (letI : Zig.Enc (BitVec 10) := Zig.intEncExt .little true 10; Zig.store (α := BitVec 10) 2 (⟨some 0, 0⟩ : Zig.Ptr) p0)
    let i3 ← Zig.load (BitVec 16) 2 (⟨some 0, 0⟩ : Zig.Ptr)
    pure (.ret i3)) : Zig.MM i10StoreBytesLocals i10StoreBytesExit).run' (default : i10StoreBytesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] i10StoreBytes

structure i10ZeroPadLocals where
  deriving Inhabited

inductive i10ZeroPadExit where
  | ret (v : BitVec 16)

def i10ZeroPad (p0 : BitVec 16) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 16) 2 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let i2 ← (letI : Zig.Enc (BitVec 10) := Zig.intEncExt .little true 10; Zig.load (BitVec 10) 2 (⟨some 0, 0⟩ : Zig.Ptr))
    let i3 ← Zig.intCast true true 16 i2 (safe := false)
    pure (.ret i3)) : Zig.MM i10ZeroPadLocals i10ZeroPadExit).run' (default : i10ZeroPadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] i10ZeroPad

structure i24RoundTripLocals where
  deriving Inhabited

inductive i24RoundTripExit where
  | ret (v : BitVec 32)

def i24RoundTrip (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 (⟨some 3, 0⟩ : Zig.Ptr) p0)
    let i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.load (BitVec 24) 4 (⟨some 3, 0⟩ : Zig.Ptr))
    let i3 ← Zig.intCast true true 32 i2 (safe := false)
    pure (.ret i3)) : Zig.MM i24RoundTripLocals i24RoundTripExit).run' (default : i24RoundTripLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] i24RoundTrip

structure i24ZeroPadLocals where
  deriving Inhabited

inductive i24ZeroPadExit where
  | ret (v : BitVec 32)

def i24ZeroPad (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.load (BitVec 24) 4 (⟨some 3, 0⟩ : Zig.Ptr))
    let i3 ← Zig.intCast true true 32 i2 (safe := false)
    pure (.ret i3)) : Zig.MM i24ZeroPadLocals i24ZeroPadExit).run' (default : i24ZeroPadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] i24ZeroPad

structure u24SetPadLocals where
  deriving Inhabited

inductive u24SetPadExit where
  | ret (v : BitVec 32)

def u24SetPad (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (⟨some 3, 0⟩ : Zig.Ptr))
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    pure (.ret i3)) : Zig.MM u24SetPadLocals u24SetPadExit).run' (default : u24SetPadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] u24SetPad

structure u24StoreBytesLocals where
  deriving Inhabited

inductive u24StoreBytesExit where
  | ret (v : BitVec 32)

def u24StoreBytes (p0 : BitVec 24) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr) (4294967295 : BitVec 32)
    let _i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 (⟨some 3, 0⟩ : Zig.Ptr) p0)
    let i3 ← Zig.load (BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    pure (.ret i3)) : Zig.MM u24StoreBytesLocals u24StoreBytesExit).run' (default : u24StoreBytesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] u24StoreBytes

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end EncExactness.V0_17_1