-- air2lean-profile: {"allocator_model":"std","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch11","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["dfp_packed_conversion","dfp_zoned_conversion","distinct_ops","enhanced_dat_2","execution_hint","fast_serialization","fp_extension","high_word","interlocked_access1","load_and_trap","load_and_zero_rightmost_byte","load_store_on_cond","load_store_on_cond_2","message_security_assist_extension3","message_security_assist_extension4","message_security_assist_extension5","miscellaneous_extensions","population_count","processor_assist","reset_reference_bits_multiple","transactional_execution","vector"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace BigEndian.Conc.V0_17_1.S390x

open scoped Zig.BigEndian

structure Pair where
  lo : BitVec 12
  hi : BitVec 20
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Pair 32 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 32 <<< 12)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 12 }

instance : Zig.Enc Pair where
  size := 4
  align := 4
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure Mode where
  bits : BitVec 16
  deriving Repr, Inhabited, DecidableEq

def Mode.off : Mode := ⟨(258 : BitVec 16)⟩
def Mode.on : Mode := ⟨(772 : BitVec 16)⟩

def Mode.toBits (e : Mode) : BitVec 16 := e.bits

def Mode.ofInt? (v : Int) : Option Mode :=
  if 0 ≤ v ∧ v ≤ 65535 then Option.some ⟨BitVec.ofInt 16 v⟩ else Option.none

def Mode.tags : Zig.TagTree Mode :=
  (.node (.node .nil 258 .off .nil) 772 .on .nil)

def Mode.isNamed (e : Mode) : Bool :=
  (Zig.TagTree.find? Mode.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Mode 16 where
  toBits := Mode.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc Mode where
  size := 2
  align := 2
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    pure ⟨b⟩

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (Zig.Allocator)
  deriving Repr, Inhabited, DecidableEq

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: concurrency.w32
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 1: concurrency.w64
  (Zig.Enc.encode ((0 : BitVec 64) : BitVec 64), 8, .global),
  -- 2: concurrency.w16
  (Zig.Enc.encode ((0 : BitVec 16) : BitVec 16), 2, .global),
  -- 3: concurrency.wi
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 4: concurrency.wb
  (Zig.Enc.encode (false : Bool), 1, .global),
  -- 5: concurrency.we
  (Zig.Enc.encode (Mode.off : Mode), 2, .global),
  -- 6: concurrency.wp
  (Zig.Enc.encode ((Zig.Packed.ofBits (0 : BitVec 32) : Pair) : Pair), 4, .global),
  -- 7: concurrency.wq
  (Zig.Enc.encode ((⟨some 0, 0⟩ : Zig.Ptr) : Zig.Ptr), 8, .global),
  -- 8: concurrency.wo
  (Zig.Enc.encode (none : Option (Zig.Ptr)), 8, .global),
  -- 9: concurrency.w8
  (Zig.Enc.encode ((0 : BitVec 8) : BitVec 8), 1, .global),
  -- 10: concurrency.w24
  ((letI : Zig.Enc (BitVec 24) := Zig.intEncExt .big false 24; Zig.Enc.encode ((0 : BitVec 24) : BitVec 24)), 4, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | adder (a : (Zig.Ptr) × (BitVec 32))
  | writer (a : (Zig.Ptr) × (BitVec 32))

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .adder (capture0, _) => [.ptr capture0, .value]
  | .writer (capture0, _) => [.ptr capture0, .value]

structure adderLocals where
  i : BitVec 32
  deriving Inhabited

inductive adderExit where
  | ret
  | br6
  | br4
  | rep5

def adder.again5 : adderExit → Bool
  | .rep5 => true
  | _ => false

def adder.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.CM Tgt adderLocals adderExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let _i10 ← Zig.atomicRmwCOf .big Zig.RmwOp.add false Zig.AtomicOrder.seqCst 4 p0 (257 : BitVec 32)
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt adderLocals adderExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def adder (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (adder.loop5 p0 p1) adder.again5) : Zig.CM Tgt adderLocals adderExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt adderLocals adderExit).run' (default : adderLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] adder.loop5 adder

structure bytesThenLoadLocals where
  deriving Inhabited

inductive bytesThenLoadExit where
  | ret (v : BitVec 32)

def bytesThenLoad (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) (p3 : BitVec 8) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i4 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let _i5 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 1⟩ : Zig.Ptr) p1
    let _i6 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 2⟩ : Zig.Ptr) p2
    let _i7 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 3⟩ : Zig.Ptr) p3
    let i8 ← Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr)
    pure (.ret i8)) : Zig.CM Tgt bytesThenLoadLocals bytesThenLoadExit).run' (default : bytesThenLoadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bytesThenLoad

structure casSwapLocals where
  deriving Inhabited

inductive casSwapExit where
  | ret (v : BitVec 64)
  | br4 (v : BitVec 64)

def casSwap (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 64) 8 (⟨some 1, 0⟩ : Zig.Ptr) p0
    let i3 ← Zig.cmpxchgCOf .big Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 8 (⟨some 1, 0⟩ : Zig.Ptr) p0 p1
    match ← ((do
      let i5 ← pure ((i3).isNone)
      if i5 then (do
        let i7 ← Zig.load (BitVec 64) 8 (⟨some 1, 0⟩ : Zig.Ptr)
        pure (.br4 i7))
      else (do
        pure (.br4 (0 : BitVec 64)))) : Zig.CM Tgt casSwapLocals casSwapExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.CM Tgt casSwapLocals casSwapExit).run' (default : casSwapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] casSwap

structure heapWordLocals where
  deriving Inhabited

inductive heapWordExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"ALC-09":[0]}
def heapWord (p0 : Zig.Allocator) (p1 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i2 ← Zig.callSharedC (Zig.Allocator.create p0 4 4)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure (i4)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 32))
      pure (.ret i6))
    | .ok v3 => (do
      let _i8 ← Zig.atomicStoreCOf .big Zig.AtomicOrder.seqCst 4 v3 p1
      let i9 ← pure (v3)
      let i10 ← Zig.callMC (Zig.load (BitVec 8) 1 (i9.elem 1 (0 : BitVec 64)))
      let i11 ← Zig.intCast false false 32 i10 (safe := false)
      let i12 ← pure (Zig.shl i11 (24 : BitVec 5))
      let i13 ← Zig.callMC (Zig.load (BitVec 8) 1 (i9.elem 1 (3 : BitVec 64)))
      let i14 ← Zig.intCast false false 32 i13 (safe := false)
      let i15 ← pure (i12 ||| i14)
      let _i16 ← Zig.callSharedC (Zig.Allocator.destroy p0 4 v3)
      let i17 ← pure ((.ok i15) : Except Zig.ErrName (BitVec 32))
      pure (.ret i17))) : Zig.CM Tgt heapWordLocals heapWordExit).run' (default : heapWordLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heapWord

structure paddedCellsLocals where
  deriving Inhabited

inductive paddedCellsExit where
  | ret (v : BitVec 32)

def paddedCells (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.trunc 24 <$> Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr)
    let i3 ← pure (Zig.addWrap i2 (66051 : BitVec 24))
    let _i4 ← Zig.atomicStoreCOf .big Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr) (BitVec.setWidth 32 i3)
    let i5 ← pure (p0)
    let i6 ← pure (Zig.trunc 12 i5)
    let _i7 ← Zig.atomicStoreUnorderedCOf .big 2 (⟨some 2, 0⟩ : Zig.Ptr) (BitVec.signExtend 16 i6)
    let i8 ← Zig.load (BitVec 8) 1 (⟨some 0, 1⟩ : Zig.Ptr)
    let i9 ← Zig.intCast false false 32 i8 (safe := false)
    let i10 ← pure (Zig.shl i9 (24 : BitVec 5))
    let i11 ← Zig.load (BitVec 8) 1 (⟨some 2, 0⟩ : Zig.Ptr)
    let i12 ← Zig.intCast false false 32 i11 (safe := false)
    let i13 ← pure (Zig.shl i12 (16 : BitVec 5))
    let i14 ← pure (i10 ||| i13)
    let i15 ← pure (i2 &&& (65535 : BitVec 24))
    let i16 ← Zig.intCast false false 32 i15 (safe := false)
    let i17 ← pure (i14 ||| i16)
    pure (.ret i17)) : Zig.CM Tgt paddedCellsLocals paddedCellsExit).run' (default : paddedCellsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] paddedCells

structure rmwCarryByte0Locals where
  deriving Inhabited

inductive rmwCarryByte0Exit where
  | ret (v : BitVec 8)

def rmwCarryByte0 (p0 : BitVec 16) (p1 : BitVec 16) : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 16) 2 (⟨some 2, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwCOf .big Zig.RmwOp.add false Zig.AtomicOrder.seqCst 2 (⟨some 2, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.load (BitVec 8) 1 (⟨some 2, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.CM Tgt rmwCarryByte0Locals rmwCarryByte0Exit).run' (default : rmwCarryByte0Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] rmwCarryByte0

structure rmwMaxLocals where
  deriving Inhabited

inductive rmwMaxExit where
  | ret (v : BitVec 32)

def rmwMax (p0 : BitVec 32) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwCOf .big Zig.RmwOp.max true Zig.AtomicOrder.seqCst 4 (⟨some 3, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.load (BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.CM Tgt rmwMaxLocals rmwMaxExit).run' (default : rmwMaxLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] rmwMax

structure storeThenBytesLocals where
  deriving Inhabited

inductive storeThenBytesExit where
  | ret (v : BitVec 32)

def storeThenBytes (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreCOf .big Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (BitVec 8) 1 (⟨some 0, 0⟩ : Zig.Ptr)
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← pure (Zig.shl i3 (24 : BitVec 5))
    let i5 ← Zig.load (BitVec 8) 1 (⟨some 0, 1⟩ : Zig.Ptr)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    let i7 ← pure (Zig.shl i6 (16 : BitVec 5))
    let i8 ← pure (i4 ||| i7)
    let i9 ← Zig.load (BitVec 8) 1 (⟨some 0, 2⟩ : Zig.Ptr)
    let i10 ← Zig.intCast false false 32 i9 (safe := false)
    let i11 ← pure (Zig.shl i10 (8 : BitVec 5))
    let i12 ← pure (i8 ||| i11)
    let i13 ← Zig.load (BitVec 8) 1 (⟨some 0, 3⟩ : Zig.Ptr)
    let i14 ← Zig.intCast false false 32 i13 (safe := false)
    let i15 ← pure (i12 ||| i14)
    pure (.ret i15)) : Zig.CM Tgt storeThenBytesLocals storeThenBytesExit).run' (default : storeThenBytesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] storeThenBytes

structure threadsAddLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive threadsAddExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def threadsAdd (p0 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).c
    let _i2 ← Zig.store (α := BitVec 32) 4 i1 (16711680 : BitVec 32)
    let i3 ← pure (i1, p0)
    let i4 ← Zig.spawnC (Tgt.adder i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure (i6)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (BitVec 32))
      pure (.ret i8))
    | .ok v5 => (do
      let i10 ← pure (i1, p0)
      let i11 ← Zig.spawnC (Tgt.adder i10)
      match i11 with
      | .error _ => (do
        let i13 ← Zig.callRC (Zig.unwrapErr i11)
        let i14 ← pure (i13)
        let i15 ← pure ((.error i14) : Except Zig.ErrName (BitVec 32))
        pure (.ret i15))
      | .ok v12 => (do
        let _i17 ← Zig.joinC v5
        let _i18 ← Zig.joinC v12
        let i19 ← pure (i1)
        let i20 ← Zig.callMC (Zig.load (BitVec 8) 1 (i19.elem 1 (0 : BitVec 64)))
        let i21 ← Zig.intCast false false 32 i20 (safe := false)
        let i22 ← pure (Zig.shl i21 (24 : BitVec 5))
        let i23 ← pure (i1)
        let i24 ← Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.seqCst 4 i23
        let i25 ← pure (i24 &&& (16777215 : BitVec 32))
        let i26 ← pure (i22 ||| i25)
        let i27 ← pure ((.ok i26) : Except Zig.ErrName (BitVec 32))
        pure (.ret i27)))) : Zig.CM Tgt threadsAddLocals threadsAddExit).run' { (default : threadsAddLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] threadsAdd

structure unorderedBoolLocals where
  deriving Inhabited

inductive unorderedBoolExit where
  | ret (v : Bool)

def unorderedBool (p0 : Bool) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreUnorderedAsCOf .big 1 (⟨some 4, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.atomicLoadUnorderedAsCOf .big (Bool) 1 (⟨some 4, 0⟩ : Zig.Ptr)
    pure (.ret i2)) : Zig.CM Tgt unorderedBoolLocals unorderedBoolExit).run' (default : unorderedBoolLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedBool

structure unorderedEnumLocals where
  deriving Inhabited

inductive unorderedEnumExit where
  | ret (v : BitVec 32)

def unorderedEnum (p0 : Mode) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreUnorderedAsCOf .big 2 (⟨some 5, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (BitVec 8) 1 (⟨some 5, 0⟩ : Zig.Ptr)
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← pure (Zig.shl i3 (16 : BitVec 5))
    let i5 ← Zig.atomicLoadUnorderedAsCOf .big (Mode) 2 (⟨some 5, 0⟩ : Zig.Ptr)
    let i6 ← pure (Mode.toBits i5)
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    let i8 ← pure (i4 ||| i7)
    pure (.ret i8)) : Zig.CM Tgt unorderedEnumLocals unorderedEnumExit).run' (default : unorderedEnumLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedEnum

structure writerLocals where
  deriving Inhabited

inductive writerExit where
  | ret

def writer (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreUnorderedCOf .big 4 p0 p1
    let i3 ← pure (Zig.addWrap p1 (1 : BitVec 32))
    let _i4 ← Zig.atomicStoreUnorderedCOf .big 4 p0 i3
    pure .ret) : Zig.CM Tgt writerLocals writerExit).run' (default : writerLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] writer

structure unorderedJoinLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive unorderedJoinExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def unorderedJoin (p0 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).c
    let _i2 ← Zig.store (α := BitVec 32) 4 i1 (0 : BitVec 32)
    let i3 ← pure (i1, p0)
    let i4 ← Zig.spawnC (Tgt.writer i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure (i6)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (BitVec 32))
      pure (.ret i8))
    | .ok v5 => (do
      let _i10 ← Zig.joinC v5
      let i11 ← pure (i1)
      let i12 ← Zig.atomicLoadUnorderedCOf .big (n := 32) 4 i11
      let i13 ← pure ((.ok i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))) : Zig.CM Tgt unorderedJoinLocals unorderedJoinExit).run' { (default : unorderedJoinLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedJoin

structure unorderedPackedLocals where
  deriving Inhabited

inductive unorderedPackedExit where
  | ret (v : BitVec 32)

def unorderedPacked (p0 : BitVec 12) (p1 : BitVec 20) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i2 ← pure { lo := p0, hi := p1 : Pair }
    let _i3 ← Zig.atomicStoreUnorderedAsCOf .big 4 (⟨some 6, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.atomicLoadUnorderedAsCOf .big (Pair) 4 (⟨some 6, 0⟩ : Zig.Ptr)
    let i5 ← Zig.load (BitVec 8) 1 (⟨some 6, 0⟩ : Zig.Ptr)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    let i7 ← pure (Zig.shl i6 (24 : BitVec 5))
    let i8 ← pure ((i4).lo)
    let i9 ← pure ((i4).hi)
    let i10 ← pure (i9 &&& (4095 : BitVec 20))
    let i11 ← Zig.intCast false false 20 i8 (safe := false)
    let i12 ← pure (Zig.addWrap i11 i10)
    let i13 ← Zig.intCast false false 32 i12 (safe := false)
    let i14 ← pure (i7 ||| i13)
    pure (.ret i14)) : Zig.CM Tgt unorderedPackedLocals unorderedPackedExit).run' (default : unorderedPackedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedPacked

structure unorderedPointersLocals where
  deriving Inhabited

inductive unorderedPointersExit where
  | ret (v : BitVec 32)
  | br4 (v : Option (Zig.Ptr))
  | br10 (v : Zig.Ptr)

def unorderedPointers (p0 : BitVec 32) (p1 : Bool) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicStoreUnorderedEncC (α := Zig.Ptr) 8 (⟨some 7, 0⟩ : Zig.Ptr) (⟨some 0, 0⟩ : Zig.Ptr)
    match ← ((do
      if p1 then (do
        pure (.br4 none))
      else (do
        pure (.br4 (some (⟨some 0, 0⟩ : Zig.Ptr))))) : Zig.CM Tgt unorderedPointersLocals unorderedPointersExit) with
    | .br4 v4 => (do
      let _i8 ← Zig.atomicStoreUnorderedEncC (α := Option (Zig.Ptr)) 8 (⟨some 8, 0⟩ : Zig.Ptr) v4
      let i9 ← Zig.atomicLoadUnorderedEncC (Zig.Ptr) 8 (⟨some 7, 0⟩ : Zig.Ptr)
      match ← ((do
        let i11 ← Zig.atomicLoadUnorderedEncC (Option (Zig.Ptr)) 8 (⟨some 8, 0⟩ : Zig.Ptr)
        let i12 ← Zig.callRC (Zig.optPtrIsSome i11)
        if i12 then (do
          let i14 ← Zig.optPayload i11
          pure (.br10 i14))
        else (do
          pure (.ret (1 : BitVec 32)))) : Zig.CM Tgt unorderedPointersLocals unorderedPointersExit) with
      | .br10 v10 => (do
        let i17 ← Zig.load (BitVec 32) 4 i9
        let i18 ← pure (Zig.addWrap i17 (1 : BitVec 32))
        let _i19 ← Zig.store (α := BitVec 32) 4 i9 i18
        let i20 ← Zig.load (BitVec 32) 4 v10
        pure (.ret i20))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt unorderedPointersLocals unorderedPointersExit).run' (default : unorderedPointersLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unorderedPointers

structure unorderedSignedLocals where
  deriving Inhabited

inductive unorderedSignedExit where
  | ret (v : BitVec 32)

def unorderedSigned (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) (p3 : BitVec 8) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i4 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let _i5 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 1⟩ : Zig.Ptr) p1
    let _i6 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 2⟩ : Zig.Ptr) p2
    let _i7 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 3⟩ : Zig.Ptr) p3
    let i8 ← Zig.atomicLoadUnorderedCOf .big (n := 32) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    pure (.ret i8)) : Zig.CM Tgt unorderedSignedLocals unorderedSignedExit).run' (default : unorderedSignedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedSigned

structure unorderedWidthsLocals where
  deriving Inhabited

inductive unorderedWidthsExit where
  | ret (v : BitVec 64)

def unorderedWidths (p0 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (Zig.trunc 8 p0)
    let _i2 ← Zig.atomicStoreUnorderedCOf .big 1 (⟨some 9, 0⟩ : Zig.Ptr) i1
    let i3 ← pure (Zig.trunc 16 p0)
    let _i4 ← Zig.atomicStoreUnorderedCOf .big 2 (⟨some 2, 0⟩ : Zig.Ptr) i3
    let i5 ← pure (Zig.trunc 24 p0)
    let _i6 ← Zig.atomicStoreUnorderedCOf .big 4 (⟨some 10, 0⟩ : Zig.Ptr) (BitVec.setWidth 32 i5)
    let _i7 ← Zig.atomicStoreUnorderedCOf .big 8 (⟨some 1, 0⟩ : Zig.Ptr) p0
    let i8 ← Zig.atomicLoadUnorderedCOf .big (n := 8) 1 (⟨some 9, 0⟩ : Zig.Ptr)
    let i9 ← Zig.atomicLoadUnorderedCOf .big (n := 16) 2 (⟨some 2, 0⟩ : Zig.Ptr)
    let i10 ← Zig.intCast false false 64 i9 (safe := false)
    let i11 ← Zig.intCast false false 64 i8 (safe := false)
    let i12 ← pure (Zig.addWrap i11 i10)
    let i13 ← Zig.trunc 24 <$> Zig.atomicLoadUnorderedCOf .big (n := 32) 4 (⟨some 10, 0⟩ : Zig.Ptr)
    let i14 ← Zig.intCast false false 64 i13 (safe := false)
    let i15 ← pure (Zig.addWrap i12 i14)
    let i16 ← Zig.atomicLoadUnorderedCOf .big (n := 64) 8 (⟨some 1, 0⟩ : Zig.Ptr)
    let i17 ← pure (Zig.addWrap i15 i16)
    let i18 ← Zig.load (BitVec 8) 1 (⟨some 1, 0⟩ : Zig.Ptr)
    let i19 ← Zig.intCast false false 64 i18 (safe := false)
    let i20 ← pure (Zig.shl i19 (56 : BitVec 6))
    let i21 ← pure (i20 ^^^ i17)
    pure (.ret i21)) : Zig.CM Tgt unorderedWidthsLocals unorderedWidthsExit).run' (default : unorderedWidthsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedWidths

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .adder a =>
    let (capture0, capture1) := a
    discard (adder capture0 capture1)
  | .writer a =>
    let (capture0, capture1) := a
    discard (writer capture0 capture1)

attribute [zig_run] dispatch

end BigEndian.Conc.V0_17_1.S390x