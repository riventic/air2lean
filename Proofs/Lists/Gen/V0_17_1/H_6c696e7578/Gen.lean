-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"},{"field":"call2","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace Lists.Gen.V0_17_1.H_6c696e7578

structure mem_Allocator_VTable where
  alloc : Zig.Ptr
  resize : Zig.Ptr
  remap : Zig.Ptr
  free : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator_VTable :=
  Zig.Enc.record 32 8 (fun (v : mem_Allocator_VTable) => (v.alloc, v.resize, v.remap, v.free)) (fun t => ({ alloc := t.1, resize := t.2.1, remap := t.2.2.1, free := t.2.2.2 } : mem_Allocator_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Ptr))))))

structure mem_Allocator where
  ptr : Zig.Ptr
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator :=
  Zig.Enc.record 16 8 (fun (v : mem_Allocator) => (v.ptr, v.vtable)) (fun t => ({ ptr := t.1, vtable := t.2 } : mem_Allocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

structure mem_Alignment where
  bits : BitVec 6
  deriving Repr, Inhabited, DecidableEq

def mem_Alignment.«1» : mem_Alignment := ⟨(0 : BitVec 6)⟩
def mem_Alignment.«2» : mem_Alignment := ⟨(1 : BitVec 6)⟩
def mem_Alignment.«4» : mem_Alignment := ⟨(2 : BitVec 6)⟩
def mem_Alignment.«8» : mem_Alignment := ⟨(3 : BitVec 6)⟩
def mem_Alignment.«16» : mem_Alignment := ⟨(4 : BitVec 6)⟩
def mem_Alignment.«32» : mem_Alignment := ⟨(5 : BitVec 6)⟩
def mem_Alignment.«64» : mem_Alignment := ⟨(6 : BitVec 6)⟩

def mem_Alignment.toBits (e : mem_Alignment) : BitVec 6 := e.bits

def mem_Alignment.ofInt? (v : Int) : Option mem_Alignment :=
  if 0 ≤ v ∧ v ≤ 63 then Option.some ⟨BitVec.ofInt 6 v⟩ else Option.none

def mem_Alignment.tags : Zig.TagTree mem_Alignment :=
  (.node (.node (.node .nil 0 .«1» .nil) 1 .«2» (.node .nil 2 .«4» .nil)) 3 .«8» (.node (.node .nil 4 .«16» .nil) 5 .«32» (.node .nil 6 .«64» .nil)))

def mem_Alignment.isNamed (e : mem_Alignment) : Bool :=
  (Zig.TagTree.find? mem_Alignment.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed mem_Alignment 6 where
  toBits := mem_Alignment.toBits
  ofBits b := ⟨b⟩

structure Node where
  val : BitVec 32
  next : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Node :=
  Zig.Enc.record 16 8 (fun (v : Node) => (v.val, v.next)) (fun t => ({ val := t.1, next := t.2 } : Node)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr)))))

structure debug_SafetyLock_State__enum_1 where
  bits : BitVec 64
  deriving Repr, Inhabited, DecidableEq

def debug_SafetyLock_State__enum_1.unlocked : debug_SafetyLock_State__enum_1 := ⟨(0 : BitVec 64)⟩
def debug_SafetyLock_State__enum_1.exclusive : debug_SafetyLock_State__enum_1 := ⟨(18446744073709551615 : BitVec 64)⟩

def debug_SafetyLock_State__enum_1.toBits (e : debug_SafetyLock_State__enum_1) : BitVec 64 := e.bits

def debug_SafetyLock_State__enum_1.ofInt? (v : Int) : Option debug_SafetyLock_State__enum_1 :=
  if 0 ≤ v ∧ v ≤ 18446744073709551615 then Option.some ⟨BitVec.ofInt 64 v⟩ else Option.none

def debug_SafetyLock_State__enum_1.tags : Zig.TagTree debug_SafetyLock_State__enum_1 :=
  (.node (.node .nil 0 .unlocked .nil) 18446744073709551615 .exclusive .nil)

def debug_SafetyLock_State__enum_1.isNamed (e : debug_SafetyLock_State__enum_1) : Bool :=
  (Zig.TagTree.find? debug_SafetyLock_State__enum_1.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed debug_SafetyLock_State__enum_1 64 where
  toBits := debug_SafetyLock_State__enum_1.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc debug_SafetyLock_State__enum_1 where
  size := 8
  align := 8
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 64 ← Zig.Enc.decode bs
    pure ⟨b⟩

structure debug_SafetyLock where
  state : debug_SafetyLock_State__enum_1
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc debug_SafetyLock :=
  Zig.Enc.record 8 8 (fun (v : debug_SafetyLock) => (v.state)) (fun t => ({ state := t } : debug_SafetyLock)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (debug_SafetyLock_State__enum_1)))

structure array_list_Aligned_u32_null where
  items : Zig.Slice
  capacity : BitVec 64
  pointer_stability : debug_SafetyLock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc array_list_Aligned_u32_null :=
  Zig.Enc.record 32 8 (fun (v : array_list_Aligned_u32_null) => (v.items, v.capacity, v.pointer_stability)) (fun t => ({ items := t.1, capacity := t.2.1, pointer_stability := t.2.2 } : array_list_Aligned_u32_null)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (debug_SafetyLock)))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 32) 0) : Vector (BitVec 32) 0), 4, .constGlobal),
  -- 1: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 32) 0) : Vector (BitVec 32) 0), 4, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8` -/
  call0 : Zig.Ptr → (Zig.Ptr) → (BitVec 64) → (mem_Alignment) → (BitVec 64) → Zig.ConcM Tgt (Option (Zig.Ptr))
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8` -/
  call1 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → (BitVec 64) → Zig.ConcM Tgt (Option (Zig.Ptr))
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize) void` -/
  call2 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal
  call1 _ _ _ _ _ _ := throw .illegal
  call2 _ _ _ _ _ := throw .illegal

structure array_list_Aligned_u32_null_growCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_growCapacityExit where
  | ret (v : BitVec 64)

def array_list_Aligned_u32_null_growCapacity (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.divTrunc false p0 (2 : BitVec 64)
    let i2 ← Zig.add false i1 (32 : BitVec 64)
    let i3 ← pure (Zig.addSat false p0 i2)
    pure (.ret i3)) : Zig.M array_list_Aligned_u32_null_growCapacityLocals array_list_Aligned_u32_null_growCapacityExit).run' (default : array_list_Aligned_u32_null_growCapacityLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_growCapacity

structure debug_assertLocals where
  deriving Inhabited

inductive debug_assertExit where
  | ret
  | br1

def debug_assert (p0 : Bool) : Zig.Result (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (!p0)
      if i2 then (do
        throw (.site debug_assertLocals 4 .unreachable))
      else (do
        pure .br1)) : Zig.M debug_assertLocals debug_assertExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.M debug_assertLocals debug_assertExit).run' (default : debug_assertLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] debug_assert

structure debug_SafetyLock_assertUnlockedLocals where
  deriving Inhabited

inductive debug_SafetyLock_assertUnlockedExit where
  | ret

def debug_SafetyLock_assertUnlocked (p0 : debug_SafetyLock) : Zig.Result (Unit) := do
  let e ← ((do
    let i1 ← pure ((p0).state)
    let i2 ← pure (i1 == debug_SafetyLock_State__enum_1.unlocked)
    let _i3 ← Zig.call (debug_assert i2)
    pure .ret) : Zig.M debug_SafetyLock_assertUnlockedLocals debug_SafetyLock_assertUnlockedExit).run' (default : debug_SafetyLock_assertUnlockedLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] debug_SafetyLock_assertUnlocked

structure array_list_Aligned_u32_null_allocatedSliceLocals where
  local1 : array_list_Aligned_u32_null
  deriving Inhabited

inductive array_list_Aligned_u32_null_allocatedSliceExit where
  | ret (v : Zig.Slice)

def array_list_Aligned_u32_null_allocatedSlice (p0 : array_list_Aligned_u32_null) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i7 ← pure (((← get).local1).capacity)
    let i8 ← pure ((((← get).local1).items).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM array_list_Aligned_u32_null_allocatedSliceLocals array_list_Aligned_u32_null_allocatedSliceExit).run' (default : array_list_Aligned_u32_null_allocatedSliceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_allocatedSlice

structure mem_absorbSentinel__anon_6f5b4b6f7cb0Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_6f5b4b6f7cb0Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_6f5b4b6f7cb0 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_6f5b4b6f7cb0Locals mem_absorbSentinel__anon_6f5b4b6f7cb0Exit).run' (default : mem_absorbSentinel__anon_6f5b4b6f7cb0Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_6f5b4b6f7cb0

structure math_isPowerOfTwo__anon_38853e1fe316Locals where
  deriving Inhabited

inductive math_isPowerOfTwo__anon_38853e1fe316Exit where
  | ret (v : Bool)

def math_isPowerOfTwo__anon_38853e1fe316 (p0 : BitVec 64) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.gt false i1 (0 : BitVec 64))
    let _i3 ← Zig.call (debug_assert i2)
    let i4 ← Zig.sub false p0 (1 : BitVec 64)
    let i5 ← pure (p0 &&& i4)
    let i6 ← pure (i5)
    let i7 ← pure (i6 == (0 : BitVec 64))
    pure (.ret i7)) : Zig.M math_isPowerOfTwo__anon_38853e1fe316Locals math_isPowerOfTwo__anon_38853e1fe316Exit).run' (default : math_isPowerOfTwo__anon_38853e1fe316Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_isPowerOfTwo__anon_38853e1fe316

structure mem_Alignment_fromByteUnitsLocals where
  deriving Inhabited

inductive mem_Alignment_fromByteUnitsExit where
  | ret (v : mem_Alignment)

def mem_Alignment_fromByteUnits (p0 : BitVec 64) : Zig.Result (mem_Alignment) := do
  let e ← ((do
    let i1 ← Zig.call (math_isPowerOfTwo__anon_38853e1fe316 p0)
    let _i2 ← Zig.call (debug_assert i1)
    let i3 ← pure (Zig.ctz 7 p0)
    let i4 ← Zig.intCast false false 6 i3
    let i5 ← Zig.enumOf (mem_Alignment.ofInt? (Zig.val false i4))
    pure (.ret i5)) : Zig.M mem_Alignment_fromByteUnitsLocals mem_Alignment_fromByteUnitsExit).run' (default : mem_Alignment_fromByteUnitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Alignment_fromByteUnits

structure mem_Allocator_free__anon_10fd68fdc68dLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_10fd68fdc68dExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_10fd68fdc68d [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_6f5b4b6f7cb0 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (4 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit).run' (default : mem_Allocator_free__anon_10fd68fdc68dLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_10fd68fdc68d

structure math_mul__anon_44faaf286c79Locals where
  deriving Inhabited

inductive math_mul__anon_44faaf286c79Exit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br3

def math_mul__anon_44faaf286c79 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← pure (Zig.mulWithOverflow false p0 p1)
    match ← ((do
      let i4 ← pure ((i2).2)
      let i5 ← pure (i4 != (0 : BitVec 1))
      if i5 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br3)) : Zig.M math_mul__anon_44faaf286c79Locals math_mul__anon_44faaf286c79Exit) with
    | .br3 => (do
      let i9 ← pure ((i2).1)
      let i10 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 64))
      pure (.ret i10))
    | e => pure e) : Zig.M math_mul__anon_44faaf286c79Locals math_mul__anon_44faaf286c79Exit).run' (default : math_mul__anon_44faaf286c79Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_mul__anon_44faaf286c79

structure mem_Allocator_remap__anon_fdce5ddbfdcfLocals where
  deriving Inhabited

inductive mem_Allocator_remap__anon_fdce5ddbfdcfExit where
  | ret (v : Option (Zig.Slice))
  | br3
  | br16
  | br29 (v : BitVec 64)
  | br40 (v : Option (Zig.Ptr))
  | br37 (v : Zig.Ptr)
  | br62
  | br69

def mem_Allocator_remap__anon_fdce5ddbfdcf [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Slice)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p0 p1)
        let i8 ← pure p1.ptr
        let i9 ← pure i8
        let i10 ← pure (i9)
        let _i11 ← pure p1.len
        let i12 ← pure (⟨i10, (0 : BitVec 64)⟩ : Zig.Slice)
        let i13 ← pure (some i12)
        pure (.ret i13))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
    | .br3 => (do
      match ← ((do
        let i17 ← pure p1.len
        let i18 ← pure (i17)
        let i19 ← pure (i18 == (0 : BitVec 64))
        if i19 then (do
          pure (.ret none))
        else (do
          pure .br16)) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
      | .br16 => (do
        let i23 ← Zig.callMC (mem_absorbSentinel__anon_6f5b4b6f7cb0 p1)
        let i24 ← pure i23.ptr
        let i25 ← pure i23.len
        let i26 ← Zig.mul false i25 (4 : BitVec 64) (safe := false)
        let i27 ← pure (i24)
        let i28 ← pure (⟨i27, i26⟩ : Zig.Slice)
        match ← ((do
          let i30 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 64) p2)
          let i31 ← pure (Zig.isNonErr i30)
          if i31 then (do
            let i33 ← Zig.callRC (Zig.unwrapPayload i30)
            pure (.br29 i33))
          else (do
            let _i35 ← Zig.callRC (Zig.unwrapErr i30)
            pure (.ret none))) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
        | .br29 v29 => (do
          match ← ((do
            let i38 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
            let i39 ← Zig.callMC Zig.returnAddress
            match ← ((do
              let i41 ← pure ((p0).vtable)
              let i42 ← Zig.callMC (Zig.ptrProject i41 (·.add 16))
              let i43 ← Zig.load (Zig.Ptr) 8 i42
              let i44 ← pure ((p0).ptr)
              let i45 ← (Zig.callC (Zig.extCall (Ext.call1 i43 i44 i28 i38 v29 i39)))
              pure (.br40 i45)) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
            | .br40 v40 => (do
              let i47 ← Zig.callRC (Zig.optPtrIsSome v40)
              if i47 then (do
                let i49 ← Zig.optPayload v40
                pure (.br37 i49))
              else (do
                pure (.ret none)))
            | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
          | .br37 v37 => (do
            let i52 ← pure v37
            let i53 ← Zig.sub false v29 (0 : BitVec 64) (safe := false)
            let i54 ← pure (⟨i52, i53⟩ : Zig.Slice)
            let i55 ← pure i54.ptr
            let i56 ← pure i54.len
            let i57 ← pure (i56 == (0 : BitVec 64))
            let i58 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i55)))
            let i59 ← pure (i58 &&& (3 : BitVec 64))
            let i60 ← pure (i59 == (0 : BitVec 64))
            let i61 ← pure (i57 || i60)
            match ← ((do
              if i61 then (do
                pure .br62)
              else (do
                throw (.site mem_Allocator_remap__anon_fdce5ddbfdcfLocals 65 .panic))) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
            | .br62 => (do
              let i67 ← Zig.rem false i56 (4 : BitVec 64)
              let i68 ← pure (i67 == (0 : BitVec 64))
              match ← ((do
                if i68 then (do
                  pure .br69)
                else (do
                  throw (.site mem_Allocator_remap__anon_fdce5ddbfdcfLocals 72 .panic))) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
              | .br69 => (do
                let i74 ← Zig.divExact false i56 (4 : BitVec 64)
                let i75 ← Zig.callMC (Zig.checkAlign 4 i55 >>= fun _ => pure (some i55))
                let i76 ← pure (i75.map fun q => (⟨q, i74⟩ : Zig.Slice))
                pure (.ret i76))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit).run' (default : mem_Allocator_remap__anon_fdce5ddbfdcfLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_remap__anon_fdce5ddbfdcf

structure mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_c9141768de1aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_c9141768de1a [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551612⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«4» p2)))
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v9)))
        let i28 ← pure (i27 &&& (3 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals 33 .panic))) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
        | .br30 => (do
          let i35 ← Zig.callMC (Zig.checkAlign 4 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit).run' (default : mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_c9141768de1a

structure mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_c9141768de1a p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810

structure mem_Allocator_alignedAlloc__anon_0b20c0554625Locals where
  deriving Inhabited

inductive mem_Allocator_alignedAlloc__anon_0b20c0554625Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_alignedAlloc__anon_0b20c0554625 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callRC (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure (v5)
        let i10 ← pure i9
        let i11 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
        let i13 ← pure ((.ok i12) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i13))) : Zig.CM Tgt mem_Allocator_alignedAlloc__anon_0b20c0554625Locals mem_Allocator_alignedAlloc__anon_0b20c0554625Exit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alignedAlloc__anon_0b20c0554625Locals mem_Allocator_alignedAlloc__anon_0b20c0554625Exit).run' (default : mem_Allocator_alignedAlloc__anon_0b20c0554625Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alignedAlloc__anon_0b20c0554625

structure array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals where
  local22 : Zig.Slice
  local40 : Zig.Slice
  deriving Inhabited

inductive array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br6
  | br17
  | br52
  | br63
  | br75

def array_list_Aligned_u32_null_ensureTotalCapacityPrecise [Ext] (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i4 ← Zig.load (debug_SafetyLock) 8 i3
    let _i5 ← Zig.callRC (debug_SafetyLock_assertUnlocked i4)
    match ← ((do
      let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i8 ← Zig.load (BitVec 64) 8 i7
      let i9 ← pure (i8)
      let i10 ← pure (p2)
      let i11 ← pure (Zig.ge false i9 i10)
      if i11 then (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      else (do
        pure .br6)) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
    | .br6 => (do
      let i15 ← Zig.load (array_list_Aligned_u32_null) 8 p0
      let i16 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i15)
      match ← ((do
        let i18 ← Zig.callC (mem_Allocator_remap__anon_fdce5ddbfdcf p1 i16 p2)
        let i19 ← Zig.callRC (Zig.optPtrIsSome (i18.map (·.ptr)))
        if i19 then (do
          let i21 ← Zig.optPayload i18
          let _i23 ← modify (fun s => { s with local22 := i21 })
          let i25 ← pure p0
          let i26 ← pure i25
          let i28 ← pure (((← get).local22).ptr)
          let _i29 ← Zig.store (α := Zig.Ptr) 8 i26 i28
          let i30 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
          let i32 ← pure (((← get).local22).len)
          let _i33 ← Zig.store (α := BitVec 64) 8 i30 i32
          pure .br17)
        else (do
          let i35 ← Zig.callC (mem_Allocator_alignedAlloc__anon_0b20c0554625 p1 p2)
          match i35 with
          | .error _ => (do
            let i37 ← Zig.callRC (Zig.unwrapErr i35)
            let i38 ← pure ((.error i37) : Except Zig.ErrName (Unit))
            pure (.ret i38))
          | .ok v36 => (do
            let _i41 ← modify (fun s => { s with local40 := v36 })
            let i43 ← pure p0
            let i44 ← Zig.callMC (Zig.ptrProject i43 (·.add 8))
            let i45 ← Zig.load (BitVec 64) 8 i44
            let i46 ← pure ((← get).local40)
            let i47 ← pure i46.ptr
            let i48 ← pure i47
            let i49 ← Zig.sub false i45 (0 : BitVec 64) (safe := false)
            let i50 ← pure i46.len
            let i51 ← pure (Zig.le false i45 i50)
            match ← ((do
              if i51 then (do
                pure .br52)
              else (do
                throw (.site array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals 55 .outOfBounds))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
            | .br52 => (do
              let i57 ← Zig.callMC (Zig.checkSliceEnd i46.len (0 : BitVec 64) i49 0 >>= fun _ => pure (⟨i48, i49⟩ : Zig.Slice))
              let i58 ← pure p0
              let i59 ← Zig.load (Zig.Slice) 8 i58
              let i60 ← pure i57.len
              let i61 ← pure i59.len
              let i62 ← pure (i60 == i61)
              match ← ((do
                if i62 then (do
                  pure .br63)
                else (do
                  throw (.site array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals 66 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
              | .br63 => (do
                let i68 ← pure i59.ptr
                let i69 ← pure i57.ptr
                let i70 ← Zig.callMC (Zig.ptrProject i68 (·.elem 4 i60))
                let i71 ← Zig.callMC (Zig.ptrProject i69 (·.elem 4 i60))
                let i72 ← Zig.callMC (Zig.ptrLe i70 i69)
                let i73 ← Zig.callMC (Zig.ptrLe i71 i68)
                let i74 ← pure (i72 || i73)
                match ← ((do
                  if i74 then (do
                    pure .br75)
                  else (do
                    throw (.site array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals 78 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
                | .br75 => (do
                  let _i80 ← Zig.callMC (Zig.memcpy 4 4 4 i57.ptr i68 i57.len i59.len)
                  let _i81 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p1 i16)
                  let i82 ← pure p0
                  let i83 ← pure i82
                  let i85 ← pure (((← get).local40).ptr)
                  let i86 ← pure (i85)
                  let _i87 ← Zig.store (α := Zig.Ptr) 8 i83 i86
                  let i88 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
                  let i90 ← pure (((← get).local40).len)
                  let _i91 ← Zig.store (α := BitVec 64) 8 i88 i90
                  pure .br17)
                | e => pure e)
              | e => pure e)
            | e => pure e))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
      | .br17 => (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit).run' (default : array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_ensureTotalCapacityPrecise

structure array_list_Aligned_u32_null_ensureTotalCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_ensureTotalCapacityExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br3

def array_list_Aligned_u32_null_ensureTotalCapacity [Ext] (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i5 ← Zig.load (BitVec 64) 8 i4
      let i6 ← pure (i5)
      let i7 ← pure (p2)
      let i8 ← pure (Zig.ge false i6 i7)
      if i8 then (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      else (do
        pure .br3)) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityLocals array_list_Aligned_u32_null_ensureTotalCapacityExit) with
    | .br3 => (do
      let i12 ← Zig.callRC (array_list_Aligned_u32_null_growCapacity p2)
      let i13 ← Zig.callC (array_list_Aligned_u32_null_ensureTotalCapacityPrecise p0 p1 i12)
      pure (.ret i13))
    | e => pure e) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityLocals array_list_Aligned_u32_null_ensureTotalCapacityExit).run' (default : array_list_Aligned_u32_null_ensureTotalCapacityLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_ensureTotalCapacity

structure array_list_Aligned_u32_null_addOneAssumeCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_addOneAssumeCapacityExit where
  | ret (v : Zig.Ptr)
  | br23

def array_list_Aligned_u32_null_addOneAssumeCapacity (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
    let i3 ← Zig.load (BitVec 64) 8 i2
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
    let i5 ← Zig.load (BitVec 64) 8 i4
    let i6 ← pure (i3)
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i6 i7)
    let _i9 ← Zig.callR (debug_assert i8)
    let i10 ← pure p0
    let i11 ← Zig.callM (Zig.ptrProject i10 (·.add 8))
    let i12 ← Zig.load (BitVec 64) 8 i11
    let i13 ← Zig.add false i12 (1 : BitVec 64)
    let _i14 ← Zig.store (α := BitVec 64) 8 i11 i13
    let i15 ← pure p0
    let i16 ← pure p0
    let i17 ← Zig.callM (Zig.ptrProject i16 (·.add 8))
    let i18 ← Zig.load (BitVec 64) 8 i17
    let i19 ← Zig.sub false i18 (1 : BitVec 64)
    let i20 ← Zig.load (Zig.Slice) 8 i15
    let i21 ← pure i20.len
    let i22 ← pure (Zig.lt false i19 i21)
    match ← ((do
      if i22 then (do
        pure .br23)
      else (do
        throw (.site array_list_Aligned_u32_null_addOneAssumeCapacityLocals 26 .outOfBounds))) : Zig.MM array_list_Aligned_u32_null_addOneAssumeCapacityLocals array_list_Aligned_u32_null_addOneAssumeCapacityExit) with
    | .br23 => (do
      let i28 ← Zig.callM (Zig.checkIndex i20.len i19) >>= fun _ => Zig.callM (Zig.ptrProject i20.ptr (·.elem 4 i19))
      pure (.ret i28))
    | e => pure e) : Zig.MM array_list_Aligned_u32_null_addOneAssumeCapacityLocals array_list_Aligned_u32_null_addOneAssumeCapacityExit).run' (default : array_list_Aligned_u32_null_addOneAssumeCapacityLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_addOneAssumeCapacity

structure array_list_Aligned_u32_null_addOneLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_addOneExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))

def array_list_Aligned_u32_null_addOne [Ext] (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 8))
    let i4 ← Zig.load (BitVec 64) 8 i3
    let i5 ← Zig.add false i4 (1 : BitVec 64)
    let i6 ← Zig.callC (array_list_Aligned_u32_null_ensureTotalCapacity p0 p1 i5)
    match i6 with
    | .error _ => (do
      let i8 ← Zig.callRC (Zig.unwrapErr i6)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i9))
    | .ok _v7 => (do
      let i11 ← Zig.callMC (array_list_Aligned_u32_null_addOneAssumeCapacity p0)
      let i12 ← pure ((.ok i11) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i12))) : Zig.CM Tgt array_list_Aligned_u32_null_addOneLocals array_list_Aligned_u32_null_addOneExit).run' (default : array_list_Aligned_u32_null_addOneLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_addOne

structure array_list_Aligned_u32_null_appendLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_appendExit where
  | ret (v : Except Zig.ErrName (Unit))

def array_list_Aligned_u32_null_append [Ext] (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (array_list_Aligned_u32_null_addOne p0 p1)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (Unit))
      pure (.ret i6))
    | .ok v4 => (do
      let _i8 ← Zig.store (α := BitVec 32) 4 v4 p2
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt array_list_Aligned_u32_null_appendLocals array_list_Aligned_u32_null_appendExit).run' (default : array_list_Aligned_u32_null_appendLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_append

structure array_list_Aligned_u32_null_clearAndFreeLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_clearAndFreeExit where
  | ret

def array_list_Aligned_u32_null_clearAndFree [Ext] (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i3 ← Zig.load (debug_SafetyLock) 8 i2
    let _i4 ← Zig.callRC (debug_SafetyLock_assertUnlocked i3)
    let i5 ← Zig.load (array_list_Aligned_u32_null) 8 p0
    let i6 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i5)
    let _i7 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p1 i6)
    let i8 ← pure p0
    let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 8))
    let _i10 ← Zig.store (α := BitVec 64) 8 i9 (0 : BitVec 64)
    let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i12 ← Zig.store (α := BitVec 64) 8 i11 (0 : BitVec 64)
    pure .ret) : Zig.CM Tgt array_list_Aligned_u32_null_clearAndFreeLocals array_list_Aligned_u32_null_clearAndFreeExit).run' (default : array_list_Aligned_u32_null_clearAndFreeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] array_list_Aligned_u32_null_clearAndFree

structure array_list_Aligned_u32_null_deinitLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_deinitExit where
  | ret

def array_list_Aligned_u32_null_deinit [Ext] (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i3 ← Zig.load (debug_SafetyLock) 8 i2
    let _i4 ← Zig.callRC (debug_SafetyLock_assertUnlocked i3)
    let i5 ← Zig.load (array_list_Aligned_u32_null) 8 p0
    let i6 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i5)
    let _i7 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p1 i6)
    let _i8 ← Zig.storeUndef (array_list_Aligned_u32_null) 8 p0
    pure .ret) : Zig.CM Tgt array_list_Aligned_u32_null_deinitLocals array_list_Aligned_u32_null_deinitExit).run' (default : array_list_Aligned_u32_null_deinitLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] array_list_Aligned_u32_null_deinit

structure array_list_Aligned_u32_null_toOwnedSliceLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_toOwnedSliceExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br7
  | br32
  | br44

def array_list_Aligned_u32_null_toOwnedSlice [Ext] (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.load (array_list_Aligned_u32_null) 8 p0
    let i3 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i2)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i5 ← Zig.load (debug_SafetyLock) 8 i4
    let _i6 ← Zig.callRC (debug_SafetyLock_assertUnlocked i5)
    match ← ((do
      let i8 ← pure p0
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 8))
      let i10 ← Zig.load (BitVec 64) 8 i9
      let i11 ← Zig.callC (mem_Allocator_remap__anon_fdce5ddbfdcf p1 i3 i10)
      let i12 ← Zig.callRC (Zig.optPtrIsSome (i11.map (·.ptr)))
      if i12 then (do
        let i14 ← Zig.optPayload i11
        let _i15 ← Zig.store (α := array_list_Aligned_u32_null) 8 p0 ({ items := (⟨(⟨some 0, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice), capacity := (0 : BitVec 64), pointer_stability := ({ state := debug_SafetyLock_State__enum_1.unlocked } : debug_SafetyLock) } : array_list_Aligned_u32_null)
        let i16 ← pure ((.ok i14) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i16))
      else (do
        pure .br7)) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit) with
    | .br7 => (do
      let i19 ← pure p0
      let i20 ← Zig.callMC (Zig.ptrProject i19 (·.add 8))
      let i21 ← Zig.load (BitVec 64) 8 i20
      let i22 ← Zig.callC (mem_Allocator_alignedAlloc__anon_0b20c0554625 p1 i21)
      match i22 with
      | .error _ => (do
        let i24 ← Zig.callRC (Zig.unwrapErr i22)
        let i25 ← pure ((.error i24) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i25))
      | .ok v23 => (do
        let i27 ← pure p0
        let i28 ← Zig.load (Zig.Slice) 8 i27
        let i29 ← pure v23.len
        let i30 ← pure i28.len
        let i31 ← pure (i29 == i30)
        match ← ((do
          if i31 then (do
            pure .br32)
          else (do
            throw (.site array_list_Aligned_u32_null_toOwnedSliceLocals 35 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit) with
        | .br32 => (do
          let i37 ← pure i28.ptr
          let i38 ← pure v23.ptr
          let i39 ← Zig.callMC (Zig.ptrProject i37 (·.elem 4 i29))
          let i40 ← Zig.callMC (Zig.ptrProject i38 (·.elem 4 i29))
          let i41 ← Zig.callMC (Zig.ptrLe i39 i38)
          let i42 ← Zig.callMC (Zig.ptrLe i40 i37)
          let i43 ← pure (i41 || i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site array_list_Aligned_u32_null_toOwnedSliceLocals 47 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit) with
          | .br44 => (do
            let _i49 ← Zig.callMC (Zig.memcpy 4 4 4 v23.ptr i37 v23.len i28.len)
            let _i50 ← Zig.callC (array_list_Aligned_u32_null_clearAndFree p0 p1)
            let i51 ← pure (v23)
            let i52 ← pure ((.ok i51) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i52))
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit).run' (default : array_list_Aligned_u32_null_toOwnedSliceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_toOwnedSlice

structure allocatorWordLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive allocatorWordExit where
  | ret (v : BitVec 64)

def allocatorWord (p0 : mem_Allocator) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).c
    let _i2 ← Zig.store (α := mem_Allocator) 8 i1 p0
    let i3 ← pure (i1)
    let i4 ← Zig.callM (Zig.load (BitVec 64) 8 (i3.elem 8 (1 : BitVec 64)))
    pure (.ret i4)) : Zig.MM allocatorWordLocals allocatorWordExit).run' { (default : allocatorWordLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] allocatorWord

structure mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_0618802aa46aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)

def mem_Allocator_allocBytesAligned__anon_0618802aa46a [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551615⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«1» p2)))
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← pure (v9)
        let i28 ← pure ((.ok i27) : Except Zig.ErrName (Zig.Ptr))
        pure (.ret i28))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit).run' (default : mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_0618802aa46a

structure mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_0618802aa46a p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43

structure mem_Allocator_alloc__anon_a8254a5f2b74Locals where
  local14 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_alloc__anon_a8254a5f2b74Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_alloc__anon_a8254a5f2b74 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s14 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callRC (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure v5
        let i10 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
        let i12 ← pure ((.ok i11) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i12))) : Zig.CM Tgt mem_Allocator_alloc__anon_a8254a5f2b74Locals mem_Allocator_alloc__anon_a8254a5f2b74Exit) with
    | .br3 v3 => (do
      let i14 ← pure (← get).local14
      let _i15 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i14 v3)
      let i16 ← pure (i14)
      let i17 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i16)
      pure (.ret i17))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alloc__anon_a8254a5f2b74Locals mem_Allocator_alloc__anon_a8254a5f2b74Exit).run' { (default : mem_Allocator_alloc__anon_a8254a5f2b74Locals) with local14 := s14 }
  Zig.free s14
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alloc__anon_a8254a5f2b74

structure mem_Allocator_dupe__anon_63991a21d32cLocals where
  deriving Inhabited

inductive mem_Allocator_dupe__anon_63991a21d32cExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br11
  | br23

def mem_Allocator_dupe__anon_63991a21d32c [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← pure p1.len
    let i3 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i6))
    | .ok v4 => (do
      let i8 ← pure v4.len
      let i9 ← pure p1.len
      let i10 ← pure (i8 == i9)
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site mem_Allocator_dupe__anon_63991a21d32cLocals 14 .panic))) : Zig.CM Tgt mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit) with
      | .br11 => (do
        let i16 ← pure p1.ptr
        let i17 ← pure v4.ptr
        let i18 ← Zig.callMC (Zig.ptrProject i16 (·.elem 1 i8))
        let i19 ← Zig.callMC (Zig.ptrProject i17 (·.elem 1 i8))
        let i20 ← Zig.callMC (Zig.ptrLe i18 i17)
        let i21 ← Zig.callMC (Zig.ptrLe i19 i16)
        let i22 ← pure (i20 || i21)
        match ← ((do
          if i22 then (do
            pure .br23)
          else (do
            throw (.site mem_Allocator_dupe__anon_63991a21d32cLocals 26 .panic))) : Zig.CM Tgt mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit) with
        | .br23 => (do
          let _i28 ← Zig.callMC (Zig.memcpy 1 1 1 v4.ptr i16 v4.len p1.len)
          let i29 ← pure ((.ok v4) : Except Zig.ErrName (Zig.Slice))
          pure (.ret i29))
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit).run' (default : mem_Allocator_dupe__anon_63991a21d32cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_dupe__anon_63991a21d32c

structure dupeLocals where
  deriving Inhabited

inductive dupeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def dupe [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_dupe__anon_63991a21d32c p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt dupeLocals dupeExit).run' (default : dupeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] dupe

structure mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals where
  deriving Inhabited

inductive mem_Allocator_dupeSentinel__anon_294b7c9823bdExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br15
  | br24
  | br36
  | br45
  | br59
  | br67

def mem_Allocator_dupeSentinel__anon_294b7c9823bd [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← pure p1.len
    let i3 ← Zig.add false i2 (1 : BitVec 64)
    let i4 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i7))
    | .ok v5 => (do
      let i9 ← pure p1.len
      let i10 ← pure v5.ptr
      let i11 ← pure i10
      let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
      let i13 ← pure v5.len
      let i14 ← pure (Zig.le false i9 i13)
      match ← ((do
        if i14 then (do
          pure .br15)
        else (do
          throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 18 .outOfBounds))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
      | .br15 => (do
        let i20 ← Zig.callMC (Zig.checkSliceEnd v5.len (0 : BitVec 64) i12 0 >>= fun _ => pure (⟨i11, i12⟩ : Zig.Slice))
        let i21 ← pure i20.len
        let i22 ← pure p1.len
        let i23 ← pure (i21 == i22)
        match ← ((do
          if i23 then (do
            pure .br24)
          else (do
            throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 27 .panic))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
        | .br24 => (do
          let i29 ← pure p1.ptr
          let i30 ← pure i20.ptr
          let i31 ← Zig.callMC (Zig.ptrProject i29 (·.elem 1 i21))
          let i32 ← Zig.callMC (Zig.ptrProject i30 (·.elem 1 i21))
          let i33 ← Zig.callMC (Zig.ptrLe i31 i30)
          let i34 ← Zig.callMC (Zig.ptrLe i32 i29)
          let i35 ← pure (i33 || i34)
          match ← ((do
            if i35 then (do
              pure .br36)
            else (do
              throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 39 .panic))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
          | .br36 => (do
            let _i41 ← Zig.callMC (Zig.memcpy 1 1 1 i20.ptr i29 i20.len p1.len)
            let i42 ← pure p1.len
            let i43 ← pure v5.len
            let i44 ← pure (Zig.lt false i42 i43)
            match ← ((do
              if i44 then (do
                pure .br45)
              else (do
                throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 48 .outOfBounds))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
            | .br45 => (do
              let i50 ← Zig.callMC (Zig.checkIndex v5.len i42) >>= fun _ => Zig.callMC (Zig.ptrProject v5.ptr (·.elem 1 i42))
              let _i51 ← Zig.store (α := BitVec 8) 1 i50 (0 : BitVec 8)
              let i52 ← pure p1.len
              let i53 ← pure v5.ptr
              let i54 ← pure i53
              let i55 ← Zig.sub false i52 (0 : BitVec 64) (safe := false)
              let i56 ← pure v5.len
              let i57 ← Zig.add false i52 (1 : BitVec 64)
              let i58 ← pure (Zig.le false i57 i56)
              match ← ((do
                if i58 then (do
                  pure .br59)
                else (do
                  throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 62 .outOfBounds))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
              | .br59 => (do
                let i64 ← Zig.callMC (Zig.checkSliceEnd v5.len (0 : BitVec 64) i55 1 >>= fun _ => pure (⟨i54, i55⟩ : Zig.Slice))
                let i65 ← Zig.callMC (Zig.checkSentinelIndex i64.len i55 >>= fun _ => Zig.load (BitVec 8) 1 (i64.ptr.elem 1 i55))
                let i66 ← pure ((0 : BitVec 8) == i65)
                match ← ((do
                  if i66 then (do
                    pure .br67)
                  else (do
                    throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 70 .panic))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
                | .br67 => (do
                  let i72 ← pure ((.ok i64) : Except Zig.ErrName (Zig.Slice))
                  pure (.ret i72))
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit).run' (default : mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_dupeSentinel__anon_294b7c9823bd

structure mem_absorbSentinel__anon_2445b0d558b2Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_2445b0d558b2Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_2445b0d558b2 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_2445b0d558b2Locals mem_absorbSentinel__anon_2445b0d558b2Exit).run' (default : mem_absorbSentinel__anon_2445b0d558b2Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_2445b0d558b2

structure mem_Allocator_free__anon_0ba161b45e0aLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_0ba161b45e0aExit where
  | ret
  | br4
  | br15

def mem_Allocator_free__anon_0ba161b45e0a [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_2445b0d558b2 p1)
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_free__anon_0ba161b45e0aLocals mem_Allocator_free__anon_0ba161b45e0aExit) with
    | .br4 => (do
      let _i11 ← pure i3.len
      let _i12 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i3.ptr i3.len none)
      let i13 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i14 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i16 ← pure ((p0).vtable)
        let i17 ← Zig.callMC (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((p0).ptr)
        let _i20 ← (Zig.callC (Zig.extCall (Ext.call2 i18 i19 i3 i13 i14)))
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_0ba161b45e0aLocals mem_Allocator_free__anon_0ba161b45e0aExit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_0ba161b45e0aLocals mem_Allocator_free__anon_0ba161b45e0aExit).run' (default : mem_Allocator_free__anon_0ba161b45e0aLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_0ba161b45e0a

structure dupeZLenLocals where
  n : BitVec 64
  deriving Inhabited

inductive dupeZLenExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br16
  | br12
  | br10
  | rep11

def dupeZLen.again11 : dupeZLenExit → Bool
  | .rep11 => true
  | _ => false

def dupeZLen.loop11 [Ext] (i3 : Zig.Slice) : Zig.CM Tgt dupeZLenLocals dupeZLenExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i13 ← pure ((← get).n)
    let i14 ← pure i3.len
    let i15 ← pure (Zig.le false i13 i14)
    match ← ((do
      if i15 then (do
        pure .br16)
      else (do
        throw (.site dupeZLenLocals 19 .outOfBounds))) : Zig.CM Tgt dupeZLenLocals dupeZLenExit) with
    | .br16 => (do
      let i21 ← Zig.callMC (Zig.checkSentinelIndex i3.len i13 >>= fun _ => Zig.load (BitVec 8) 1 (i3.ptr.elem 1 i13))
      let i22 ← pure (i21 != (0 : BitVec 8))
      if i22 then (do
        let i24 ← pure ((← get).n)
        let i25 ← Zig.add false i24 (1 : BitVec 64)
        let _i26 ← modify (fun s => { s with n := i25 })
        pure .br12)
      else (do
        pure .br10))
    | e => pure e) : Zig.CM Tgt dupeZLenLocals dupeZLenExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def dupeZLen [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_dupeSentinel__anon_294b7c9823bd p0 p1)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure (i4)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 64))
      pure (.ret i6))
    | .ok v3 => (do
      let _i9 ← modify (fun s => { s with n := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (dupeZLen.loop11 v3) dupeZLen.again11) : Zig.CM Tgt dupeZLenLocals dupeZLenExit) with
      | .br10 => (do
        let i30 ← pure ((← get).n)
        let _i31 ← Zig.callC (mem_Allocator_free__anon_0ba161b45e0a p0 v3)
        let i32 ← pure ((.ok i30) : Except Zig.ErrName (BitVec 64))
        pure (.ret i32))
      | e => pure e)) : Zig.CM Tgt dupeZLenLocals dupeZLenExit).run' (default : dupeZLenLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] dupeZLen.loop11 dupeZLen

structure evensLocals where
  list : Zig.Ptr
  local4 : BitVec 64
  deriving Inhabited

inductive evensExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br16
  | br10
  | br7
  | rep8

def evens.again8 : evensExit → Bool
  | .rep8 => true
  | _ => false

def evens.loop8 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (i2 : Zig.Ptr) (i6 : BitVec 64) : Zig.CM Tgt evensLocals evensExit := do
  Zig.callMC Zig.tick
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.callMC (Zig.checkIndex p1.len i9 >>= fun _ => Zig.load (BitVec 32) 4 (p1.ptr.elem 4 i9))
      match ← ((do
        let i17 ← Zig.rem false i15 (2 : BitVec 32)
        let i18 ← pure (i17 == (0 : BitVec 32))
        if i18 then (do
          let i20 ← Zig.callC (array_list_Aligned_u32_null_append i2 p0 i15)
          match i20 with
          | .error _ => (do
            let i22 ← Zig.callRC (Zig.unwrapErr i20)
            let _i23 ← Zig.callC (array_list_Aligned_u32_null_deinit i2 p0)
            let i24 ← pure (i22)
            let i25 ← pure ((.error i24) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i25))
          | .ok _v21 => (do
            pure .br16))
        else (do
          pure .br16)) : Zig.CM Tgt evensLocals evensExit) with
      | .br16 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br7)) : Zig.CM Tgt evensLocals evensExit) with
  | .br10 => (do
    let i31 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local4 := i31 })
    pure .rep8)
  | e => pure e

def evens [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s2 ← Zig.allocStack 32 8
  let e ← ((do
    let i2 ← pure (← get).list
    let _i3 ← Zig.store (α := array_list_Aligned_u32_null) 8 i2 ({ items := (⟨(⟨some 1, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice), capacity := (0 : BitVec 64), pointer_stability := ({ state := debug_SafetyLock_State__enum_1.unlocked } : debug_SafetyLock) } : array_list_Aligned_u32_null)
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p1.len
    match ← ((do
      Zig.loop (evens.loop8 p0 p1 i2 i6) evens.again8) : Zig.CM Tgt evensLocals evensExit) with
    | .br7 => (do
      let i34 ← Zig.callC (array_list_Aligned_u32_null_toOwnedSlice i2 p0)
      let i35 ← pure (Zig.isNonErr i34)
      if i35 then (do
        let i37 ← pure (i34)
        pure (.ret i37))
      else (do
        let _i39 ← Zig.callC (array_list_Aligned_u32_null_deinit i2 p0)
        let i40 ← pure (i34)
        pure (.ret i40)))
    | e => pure e) : Zig.CM Tgt evensLocals evensExit).run' { (default : evensLocals) with list := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] evens.loop8 evens

structure mem_Allocator_destroy__anon_a9add1f02861Locals where
  deriving Inhabited

inductive mem_Allocator_destroy__anon_a9add1f02861Exit where
  | ret
  | br8

def mem_Allocator_destroy__anon_a9add1f02861 [Ext] (p0 : mem_Allocator) (p1 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure (p1)
    let i3 ← pure i2
    let i4 ← pure (i3)
    let i5 ← pure (⟨i4, (16 : BitVec 64)⟩ : Zig.Slice)
    let i6 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
    let i7 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i9 ← pure ((p0).vtable)
      let i10 ← Zig.callMC (Zig.ptrProject i9 (·.add 24))
      let i11 ← Zig.load (Zig.Ptr) 8 i10
      let i12 ← pure ((p0).ptr)
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call2 i11 i12 i5 i6 i7)))
      pure .br8) : Zig.CM Tgt mem_Allocator_destroy__anon_a9add1f02861Locals mem_Allocator_destroy__anon_a9add1f02861Exit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt mem_Allocator_destroy__anon_a9add1f02861Locals mem_Allocator_destroy__anon_a9add1f02861Exit).run' (default : mem_Allocator_destroy__anon_a9add1f02861Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_destroy__anon_a9add1f02861

structure freeAllLocals where
  p : Option (Zig.Ptr)
  deriving Inhabited

inductive freeAllExit where
  | ret
  | br6
  | br4
  | rep5

def freeAll.again5 : freeAllExit → Bool
  | .rep5 => true
  | _ => false

def freeAll.loop5 [Ext] (p0 : mem_Allocator) : Zig.CM Tgt freeAllLocals freeAllExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← pure ((← get).p)
    let i8 ← Zig.callRC (Zig.optPtrIsSome i7)
    if i8 then (do
      let i10 ← Zig.optPayload i7
      let i11 ← pure i10
      let i12 ← Zig.load (Option (Zig.Ptr)) 8 i11
      let _i13 ← modify (fun s => { s with p := i12 })
      let _i14 ← Zig.callC (mem_Allocator_destroy__anon_a9add1f02861 p0 i10)
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt freeAllLocals freeAllExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def freeAll [Ext] (p0 : mem_Allocator) (p1 : Option (Zig.Ptr)) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := p1 })
    match ← ((do
      Zig.loop (freeAll.loop5 p0) freeAll.again5) : Zig.CM Tgt freeAllLocals freeAllExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt freeAllLocals freeAllExit).run' (default : freeAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] freeAll.loop5 freeAll

structure mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_caf344927ceaExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_caf344927cea [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551608⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«8» p2)))
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v9)))
        let i28 ← pure (i27 &&& (7 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals 33 .panic))) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
        | .br30 => (do
          let i35 ← Zig.callMC (Zig.checkAlign 8 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit).run' (default : mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_caf344927cea

structure mem_Allocator_create__anon_48603a336c43Locals where
  local11 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_create__anon_48603a336c43Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br2 (v : Except Zig.ErrName (Zig.Ptr))

def mem_Allocator_create__anon_48603a336c43 [Ext] (p0 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let s11 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i3 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_caf344927cea p0 (16 : BitVec 64) i1)
      match i3 with
      | .error _ => (do
        let i5 ← Zig.callRC (Zig.unwrapErr i3)
        let i6 ← pure ((.error i5) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i6))
      | .ok v4 => (do
        let i8 ← pure (v4)
        let i9 ← pure ((.ok i8) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i9))) : Zig.CM Tgt mem_Allocator_create__anon_48603a336c43Locals mem_Allocator_create__anon_48603a336c43Exit) with
    | .br2 v2 => (do
      let i11 ← pure (← get).local11
      let _i12 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.store (α := Except Zig.ErrName (Zig.Ptr)) 8 i11 v2)
      let i13 ← pure (i11)
      let i14 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.load (Except Zig.ErrName (Zig.Ptr)) 8 i13)
      pure (.ret i14))
    | e => pure e) : Zig.CM Tgt mem_Allocator_create__anon_48603a336c43Locals mem_Allocator_create__anon_48603a336c43Exit).run' { (default : mem_Allocator_create__anon_48603a336c43Locals) with local11 := s11 }
  Zig.free s11
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_create__anon_48603a336c43

structure pushLocals where
  deriving Inhabited

inductive pushExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))

def push [Ext] (p0 : mem_Allocator) (p1 : Option (Zig.Ptr)) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    let i3 ← Zig.callC (mem_Allocator_create__anon_48603a336c43 p0)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← Zig.callMC (Zig.ptrProject v4 (·.add 8))
      let _i10 ← Zig.store (α := BitVec 32) 4 i9 p2
      let i11 ← pure v4
      let _i12 ← Zig.store (α := Option (Zig.Ptr)) 8 i11 p1
      let i13 ← pure ((.ok v4) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i13))) : Zig.CM Tgt pushLocals pushExit).run' (default : pushLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] push

structure reverseLocals where
  prev : Option (Zig.Ptr)
  cur : Option (Zig.Ptr)
  deriving Inhabited

inductive reverseExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br5
  | rep6

def reverse.again6 : reverseExit → Bool
  | .rep6 => true
  | _ => false

def reverse.loop6  : Zig.MM reverseLocals reverseExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).cur)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      let i12 ← pure i11
      let i13 ← Zig.load (Option (Zig.Ptr)) 8 i12
      let _i14 ← modify (fun s => { s with cur := i13 })
      let i15 ← pure i11
      let i16 ← pure ((← get).prev)
      let _i17 ← Zig.store (α := Option (Zig.Ptr)) 8 i15 i16
      let i18 ← pure (some i11)
      let _i19 ← modify (fun s => { s with prev := i18 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM reverseLocals reverseExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def reverse (p0 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with prev := none })
    let _i4 ← modify (fun s => { s with cur := p0 })
    match ← ((do
      Zig.loop (reverse.loop6 ) reverse.again6) : Zig.MM reverseLocals reverseExit) with
    | .br5 => (do
      let i23 ← pure ((← get).prev)
      pure (.ret i23))
    | e => pure e) : Zig.MM reverseLocals reverseExit).run' (default : reverseLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] reverse.loop6 reverse

structure sumLocals where
  s : BitVec 64
  p : Option (Zig.Ptr)
  deriving Inhabited

inductive sumExit where
  | ret (v : BitVec 64)
  | br7
  | br5
  | rep6

def sum.again6 : sumExit → Bool
  | .rep6 => true
  | _ => false

def sum.loop6  : Zig.MM sumLocals sumExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).p)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      let i12 ← pure ((← get).s)
      let i13 ← Zig.callM (Zig.ptrProject i11 (·.add 8))
      let i14 ← Zig.load (BitVec 32) 4 i13
      let i15 ← Zig.intCast false false 64 i14 (safe := false)
      let i16 ← Zig.add false i12 i15
      let _i17 ← modify (fun s => { s with s := i16 })
      let i18 ← pure i11
      let i19 ← Zig.load (Option (Zig.Ptr)) 8 i18
      let i20 ← pure (i19)
      let _i21 ← modify (fun s => { s with p := i20 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM sumLocals sumExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def sum (p0 : Option (Zig.Ptr)) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with s := (0 : BitVec 64) })
    let _i4 ← modify (fun s => { s with p := p0 })
    match ← ((do
      Zig.loop (sum.loop6 ) sum.again6) : Zig.MM sumLocals sumExit) with
    | .br5 => (do
      let i25 ← pure ((← get).s)
      pure (.ret i25))
    | e => pure e) : Zig.MM sumLocals sumExit).run' (default : sumLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sum.loop6 sum

structure listSumLocals where
  head : Option (Zig.Ptr)
  local4 : BitVec 64
  deriving Inhabited

inductive listSumExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br10
  | br7
  | br35 (v : BitVec 64)
  | rep8

def listSum.again8 : listSumExit → Bool
  | .rep8 => true
  | _ => false

def listSum.loop8 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (i6 : BitVec 64) : Zig.CM Tgt listSumLocals listSumExit := do
  Zig.callMC Zig.tick
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.callMC (Zig.checkIndex p1.len i9 >>= fun _ => Zig.load (BitVec 32) 4 (p1.ptr.elem 4 i9))
      let i16 ← pure ((← get).head)
      let i17 ← Zig.callC (push p0 i16 i15)
      match i17 with
      | .error _ => (do
        let i19 ← Zig.callRC (Zig.unwrapErr i17)
        let i20 ← pure ((← get).head)
        let _i21 ← Zig.callC (freeAll p0 i20)
        let i22 ← pure (i19)
        let i23 ← pure ((.error i22) : Except Zig.ErrName (BitVec 64))
        pure (.ret i23))
      | .ok v18 => (do
        let i25 ← pure (some v18)
        let _i26 ← modify (fun s => { s with head := i25 })
        pure .br10))
    else (do
      pure .br7)) : Zig.CM Tgt listSumLocals listSumExit) with
  | .br10 => (do
    let i29 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i30 ← modify (fun s => { s with local4 := i29 })
    pure .rep8)
  | e => pure e

def listSum [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with head := none })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p1.len
    match ← ((do
      Zig.loop (listSum.loop8 p0 p1 i6) listSum.again8) : Zig.CM Tgt listSumLocals listSumExit) with
    | .br7 => (do
      let i32 ← pure ((← get).head)
      let i33 ← Zig.callMC (reverse i32)
      let _i34 ← modify (fun s => { s with head := i33 })
      match ← ((do
        let i36 ← pure ((← get).head)
        let i37 ← Zig.callRC (Zig.optPtrIsSome i36)
        if i37 then (do
          let i39 ← Zig.optPayload i36
          let i40 ← Zig.callMC (Zig.ptrProject i39 (·.add 8))
          let i41 ← Zig.load (BitVec 32) 4 i40
          let i42 ← Zig.intCast false false 64 i41 (safe := false)
          pure (.br35 i42))
        else (do
          pure (.br35 (0 : BitVec 64)))) : Zig.CM Tgt listSumLocals listSumExit) with
      | .br35 v35 => (do
        let i45 ← pure (Zig.shl v35 (32 : BitVec 6))
        let i46 ← pure ((← get).head)
        let i47 ← pure (i46)
        let i48 ← Zig.callMC (sum i47)
        let i49 ← Zig.add false i45 i48
        let i50 ← pure ((← get).head)
        let _i51 ← Zig.callC (freeAll p0 i50)
        let i52 ← pure ((.ok i49) : Except Zig.ErrName (BitVec 64))
        pure (.ret i52))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt listSumLocals listSumExit).run' (default : listSumLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] listSum.loop8 listSum

structure mem_Allocator_alloc__anon_9d65d080a5efLocals where
  local15 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_alloc__anon_9d65d080a5efExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_alloc__anon_9d65d080a5ef [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s15 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callRC (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure (v5)
        let i10 ← pure i9
        let i11 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
        let i13 ← pure ((.ok i12) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i13))) : Zig.CM Tgt mem_Allocator_alloc__anon_9d65d080a5efLocals mem_Allocator_alloc__anon_9d65d080a5efExit) with
    | .br3 v3 => (do
      let i15 ← pure (← get).local15
      let _i16 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i15 v3)
      let i17 ← pure (i15)
      let i18 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i17)
      pure (.ret i18))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alloc__anon_9d65d080a5efLocals mem_Allocator_alloc__anon_9d65d080a5efExit).run' { (default : mem_Allocator_alloc__anon_9d65d080a5efLocals) with local15 := s15 }
  Zig.free s15
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alloc__anon_9d65d080a5ef

structure sumRangeLocals where
  local8 : BitVec 64
  s : BitVec 64
  local29 : BitVec 64
  deriving Inhabited

inductive sumRangeExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br14
  | br11
  | br35
  | br32
  | rep12
  | rep33

def sumRange.again33 : sumRangeExit → Bool
  | .rep33 => true
  | _ => false

def sumRange.again12 : sumRangeExit → Bool
  | .rep12 => true
  | _ => false

def sumRange.loop33 [Ext] (i3 : Zig.Slice) (i31 : BitVec 64) : Zig.CM Tgt sumRangeLocals sumRangeExit := do
  Zig.callMC Zig.tick
  let i34 ← pure ((← get).local29)
  match ← ((do
    let i36 ← pure (i34)
    let i37 ← pure (i31)
    let i38 ← pure (Zig.lt false i36 i37)
    if i38 then (do
      let i40 ← Zig.callMC (Zig.checkIndex i3.len i34 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i34))
      let i41 ← pure ((← get).s)
      let i42 ← Zig.intCast false false 64 i40 (safe := false)
      let i43 ← Zig.add false i41 i42
      let _i44 ← modify (fun s => { s with s := i43 })
      pure .br35)
    else (do
      pure .br32)) : Zig.CM Tgt sumRangeLocals sumRangeExit) with
  | .br35 => (do
    let i47 ← Zig.add false i34 (1 : BitVec 64) (safe := false)
    let _i48 ← modify (fun s => { s with local29 := i47 })
    pure .rep33)
  | e => pure e

def sumRange.loop12 [Ext] (i3 : Zig.Slice) (i10 : BitVec 64) : Zig.CM Tgt sumRangeLocals sumRangeExit := do
  Zig.callMC Zig.tick
  let i13 ← pure ((← get).local8)
  match ← ((do
    let i15 ← pure (i13)
    let i16 ← pure (i10)
    let i17 ← pure (Zig.lt false i15 i16)
    if i17 then (do
      let i19 ← Zig.callMC (Zig.checkIndex i3.len i13) >>= fun _ => Zig.callMC (Zig.ptrProject i3.ptr (·.elem 4 i13))
      let i20 ← pure (Zig.trunc 32 i13)
      let _i21 ← Zig.store (α := BitVec 32) 4 i19 i20
      pure .br14)
    else (do
      pure .br11)) : Zig.CM Tgt sumRangeLocals sumRangeExit) with
  | .br14 => (do
    let i24 ← Zig.add false i13 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local8 := i24 })
    pure .rep12)
  | e => pure e

def sumRange [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_alloc__anon_9d65d080a5ef p0 p1)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure (i4)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 64))
      pure (.ret i6))
    | .ok v3 => (do
      let _i9 ← modify (fun s => { s with local8 := (0 : BitVec 64) })
      let i10 ← pure v3.len
      match ← ((do
        Zig.loop (sumRange.loop12 v3 i10) sumRange.again12) : Zig.CM Tgt sumRangeLocals sumRangeExit) with
      | .br11 => (do
        let _i28 ← modify (fun s => { s with s := (0 : BitVec 64) })
        let _i30 ← modify (fun s => { s with local29 := (0 : BitVec 64) })
        let i31 ← pure v3.len
        match ← ((do
          Zig.loop (sumRange.loop33 v3 i31) sumRange.again33) : Zig.CM Tgt sumRangeLocals sumRangeExit) with
        | .br32 => (do
          let i50 ← pure ((← get).s)
          let _i51 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p0 v3)
          let i52 ← pure ((.ok i50) : Except Zig.ErrName (BitVec 64))
          pure (.ret i52))
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt sumRangeLocals sumRangeExit).run' (default : sumRangeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sumRange.loop33 sumRange.loop12 sumRange

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end Lists.Gen.V0_17_1.H_6c696e7578