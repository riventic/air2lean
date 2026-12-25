-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace UndefOperands

structure Rec where
  len : BitVec 8
  buf : Vector (BitVec 16) 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Rec :=
  Zig.Enc.record 8 2 (fun (v : Rec) => (v.len, v.buf)) (fun t => ({ len := t.1, buf := t.2 } : Rec)) (Zig.Enc.Parts.cons 6 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Vector (BitVec 16) 3))))

structure Pair where
  a : BitVec 32
  b : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pair :=
  Zig.Enc.record 8 4 (fun (v : Pair) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : Pair)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: undef_operands.rec
  (Zig.Enc.encode (({ len := (0 : BitVec 8), buf := (#v[(0 : BitVec 16), (0 : BitVec 16), (0 : BitVec 16)] : Vector (BitVec 16) 3) } : Rec) : Rec), 2, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure localALocals where
  s : Zig.Ptr
  deriving Inhabited

inductive localAExit where
  | ret (v : BitVec 32)

def localA  : Zig.MemM (BitVec 32) := do
  let s0 ← Zig.allocStack 8 4
  let e ← ((do
    let i0 ← pure (← get).s
    let _i1 ← Zig.storeBytes i0 4 (Zig.writeBytes (Zig.Enc.encode (({ a := (1 : BitVec 32), b := (0#32) } : Pair) : Pair)) 4 (Array.replicate 4 .undef))
    let i2 ← pure i0
    let i3 ← Zig.load (BitVec 32) 4 i2
    pure (.ret i3)) : Zig.MM localALocals localAExit).run' { (default : localALocals) with s := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] localA

structure localBLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive localBExit where
  | ret (v : BitVec 32)

def localB  : Zig.MemM (BitVec 32) := do
  let s0 ← Zig.allocStack 8 4
  let e ← ((do
    let i0 ← pure (← get).s
    let _i1 ← Zig.storeBytes i0 4 (Zig.writeBytes (Zig.Enc.encode (({ a := (1 : BitVec 32), b := (0#32) } : Pair) : Pair)) 4 (Array.replicate 4 .undef))
    let i2 ← Zig.callM (Zig.ptrProject i0 (·.add 4))
    let i3 ← Zig.load (BitVec 32) 4 i2
    pure (.ret i3)) : Zig.MM localBLocals localBExit).run' { (default : localBLocals) with s := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] localB

structure recLenLocals where
  deriving Inhabited

inductive recLenExit where
  | ret (v : BitVec 8)

def recLen  : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let _i0 ← Zig.storeBytes (⟨some 0, 0⟩ : Zig.Ptr) 2 (Zig.writeBytes (Zig.Enc.encode (({ len := (2 : BitVec 8), buf := (#v[(1 : BitVec 16), (0#16), (3 : BitVec 16)] : Vector (BitVec 16) 3) } : Rec) : Rec)) 2 (Array.replicate 2 .undef))
    let i1 ← Zig.load (BitVec 8) 1 (⟨some 0, 6⟩ : Zig.Ptr)
    pure (.ret i1)) : Zig.MM recLenLocals recLenExit).run' (default : recLenLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] recLen

structure recMidLocals where
  deriving Inhabited

inductive recMidExit where
  | ret (v : BitVec 16)

def recMid  : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let _i0 ← Zig.storeBytes (⟨some 0, 0⟩ : Zig.Ptr) 2 (Zig.writeBytes (Zig.Enc.encode (({ len := (2 : BitVec 8), buf := (#v[(1 : BitVec 16), (0#16), (3 : BitVec 16)] : Vector (BitVec 16) 3) } : Rec) : Rec)) 2 (Array.replicate 2 .undef))
    let i1 ← Zig.load (BitVec 16) 2 (⟨some 0, 2⟩ : Zig.Ptr)
    pure (.ret i1)) : Zig.MM recMidLocals recMidExit).run' (default : recMidLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] recMid

structure storePairLocals where
  deriving Inhabited

inductive storePairExit where
  | ret

def storePair (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i1 ← Zig.storeBytes p0 4 (Zig.writeBytes (Zig.Enc.encode (({ a := (1 : BitVec 32), b := (0#32) } : Pair) : Pair)) 4 (Array.replicate 4 .undef))
    pure .ret) : Zig.MM storePairLocals storePairExit).run' (default : storePairLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] storePair

end UndefOperands