-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace TupleMemory.V0_14_1

inductive UTag where
  | none
  | pair
  deriving Repr, Inhabited, DecidableEq

def UTag.toBits : UTag → BitVec 1
  | .none => (0 : BitVec 1)
  | .pair => (1 : BitVec 1)

def UTag.tags : Zig.TagTree UTag :=
  (.node (.node .nil 0 .none .nil) 1 .pair .nil)

def UTag.ofInt? (v : Int) : Option UTag := Zig.TagTree.find? UTag.tags v

def UTag.isNamed (_ : UTag) : Bool := true

instance : Zig.Packed UTag 1 where
  toBits := UTag.toBits
  ofBits b := (UTag.ofInt? (Zig.val false b)).getD default
  valid b := (UTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc UTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match UTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive U where
  | none
  | pair (v : Option (BitVec 16) × BitVec 64)
  | undef_pair (v : Option (BitVec 16) × BitVec 64) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def U.tag : U → UTag
  | .none => .none
  | .pair _ => .pair
  | .undef_pair _ _ => .pair

def U.get_none : U → Zig.Result (Unit)
  | .none => pure ()
  | _ => throw .illegal

def U.modify_none (_g : Unit → Unit) : U → U
  | .none => .none
  | _ => .none

def U.setTag_none : U → U
  | .none => .none
  | _ => .none

def U.get_pair : U → Zig.Result (Option (BitVec 16) × BitVec 64)
  | .pair v => pure v
  | .undef_pair _ _ => throw .unspecified
  | _ => throw .illegal

def U.modify_pair (g : Option (BitVec 16) × BitVec 64 → Option (BitVec 16) × BitVec 64) : U → U
  | .pair v => .pair (g v)
  | .undef_pair v w => .undef_pair (g v) w
  | _ => .undef_pair (g default) []

def U.setTag_pair : U → U
  | .pair v => .pair v
  | .undef_pair v w => .undef_pair v w
  | _ => .undef_pair default []

def U.set_pair (v : Option (BitVec 16) × BitVec 64) (_ : U) : U := .pair v

/-- The arms of `U`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def U.encArms (d₀ : Zig.Enc (Option (BitVec 16) × BitVec 64)) : Zig.Enc.Arms U UTag where
  parts v := match v with
    | .none => []
    | .pair x₀ => [(0, d₀.encode x₀)]
    | .undef_pair _ _ => []
  decode t bs := match t with
    | .none => pure .none
    | .pair => do pure (.pair (← @Zig.Enc.decodeAt _ d₀ bs 0))

instance : Zig.Enc U :=
  Zig.Enc.tagged 24 8 16 (inferInstance : Zig.Enc UTag) U.tag (U.encArms (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Option (BitVec 16))) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))))

structure Holder where
  tag : BitVec 8
  pair : BitVec 16 × BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Holder :=
  Zig.Enc.record 12 4 (fun (v : Holder) => (v.tag, v.pair)) (fun t => ({ tag := t.1, pair := t.2 } : Holder)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 8 4 4 (inferInstance : Zig.Enc (BitVec 32))))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: tuple_memory.g3
  ((letI : Zig.Enc (BitVec 8 × BitVec 32 × BitVec 8) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.tupleLast 12 4 8 (inferInstance : Zig.Enc (BitVec 8)))); Zig.Enc.encode ((((0 : BitVec 8), (0 : BitVec 32), (0 : BitVec 8)) : BitVec 8 × BitVec 32 × BitVec 8) : BitVec 8 × BitVec 32 × BitVec 8)), 4, .global),
  -- 1: tuple_memory.ge
  ((letI : Zig.Enc (Option (Zig.ErrName) × BitVec 64) := Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.Enc.encode (((none, (0 : BitVec 64)) : Option (Zig.ErrName) × BitVec 64) : Option (Zig.ErrName) × BitVec 64)), 8, .global),
  -- 2: tuple_memory.ga
  ((letI : Zig.Enc (Vector (BitVec 16 × BitVec 64) 3) := Zig.Enc.vectorWith 3 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))); Zig.Enc.encode ((#v[(((0 : BitVec 16), (0 : BitVec 64)) : BitVec 16 × BitVec 64), (((0 : BitVec 16), (0 : BitVec 64)) : BitVec 16 × BitVec 64), (((0 : BitVec 16), (0 : BitVec 64)) : BitVec 16 × BitVec 64)] : Vector (BitVec 16 × BitVec 64) 3) : Vector (BitVec 16 × BitVec 64) 3)), 8, .global),
  -- 3: tuple_memory.gh
  (Zig.Enc.encode (({ tag := (0 : BitVec 8), pair := (((0 : BitVec 16), (0 : BitVec 32)) : BitVec 16 × BitVec 32) } : Holder) : Holder), 4, .global),
  -- 4: tuple_memory.gn
  ((letI : Zig.Enc (BitVec 8 × (BitVec 16 × BitVec 64)) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 24 8 8 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))))); Zig.Enc.encode ((((0 : BitVec 8), (((0 : BitVec 16), (0 : BitVec 64)) : BitVec 16 × BitVec 64)) : BitVec 8 × (BitVec 16 × BitVec 64)) : BitVec 8 × (BitVec 16 × BitVec 64))), 8, .global),
  -- 5: tuple_memory.go
  ((letI : Zig.Enc (Option (BitVec 16 × BitVec 64)) := Zig.Enc.optionWith (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))); Zig.Enc.encode (none : Option (BitVec 16 × BitVec 64))), 8, .global),
  -- 6: tuple_memory.gs
  ((letI : Zig.Enc (BitVec 8 × Zig.Slice) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 24 8 8 (inferInstance : Zig.Enc (Zig.Slice))); Zig.Enc.encode ((((0 : BitVec 8), (⟨(⟨some 9, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice)) : BitVec 8 × Zig.Slice) : BitVec 8 × Zig.Slice)), 8, .global),
  -- 7: tuple_memory.word
  (Zig.Enc.encode ((#v[(16 : BitVec 8), (32 : BitVec 8), (48 : BitVec 8), (64 : BitVec 8)] : Vector (BitVec 8) 4) : Vector (BitVec 8) 4), 1, .constGlobal),
  -- 8: tuple_memory.gu
  (Zig.Enc.encode (U.none : U), 8, .global),
  -- 9: a constant
  (Zig.Enc.encode ((#v[(0 : BitVec 8)] : Vector (BitVec 8) 1) : Vector (BitVec 8) 1), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure sumPtrLocals where
  deriving Inhabited

inductive sumPtrExit where
  | ret (v : BitVec 64)

def sumPtr (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.load (BitVec 16) 2 i1
    let i3 ← Zig.callM (Zig.ptrProject p0 (·.add 8))
    let i4 ← Zig.load (BitVec 64) 8 i3
    let i5 ← Zig.intCast false false 64 i2 (safe := false)
    let i6 ← Zig.add false i5 i4
    pure (.ret i6)) : Zig.MM sumPtrLocals sumPtrExit).run' (default : sumPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sumPtr

structure byPointerLocals where
  t : Zig.Ptr
  deriving Inhabited

inductive byPointerExit where
  | ret (v : BitVec 64)

def byPointer (p0 : BitVec 16) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 8
  let e ← ((do
    let i2 ← pure (← get).t
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 16) 2 i3 p0
    let i5 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let _i6 ← Zig.store (α := BitVec 64) 8 i5 p1
    let i7 ← pure i2
    let i8 ← Zig.load (BitVec 16) 2 i7
    let i9 ← pure (Zig.addWrap i8 (1 : BitVec 16))
    let _i10 ← Zig.store (α := BitVec 16) 2 i7 i9
    let i11 ← pure (i2)
    let i12 ← Zig.callM (sumPtr i11)
    pure (.ret i12)) : Zig.MM byPointerLocals byPointerExit).run' { (default : byPointerLocals) with t := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] byPointer

structure byteAtLocals where
  deriving Inhabited

inductive byteAtExit where
  | ret (v : BitVec 8)
  | br8

def byteAt (p0 : BitVec 8) (p1 : BitVec 32) (p2 : BitVec 8) (p3 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let _i4 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let _i5 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 4⟩ : Zig.Ptr) p1
    let _i6 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 8⟩ : Zig.Ptr) p2
    let i7 ← pure (Zig.lt false p3 (12 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site byteAtLocals 11 .outOfBounds))) : Zig.MM byteAtLocals byteAtExit) with
    | .br8 => (do
      let i13 ← Zig.callM (Zig.checkIndex (12 : BitVec 64) p3 >>= fun _ => Zig.load (BitVec 8) 1 ((⟨some 0, 0⟩ : Zig.Ptr).elem 1 p3))
      pure (.ret i13))
    | e => pure e) : Zig.MM byteAtLocals byteAtExit).run' (default : byteAtLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] byteAt

structure errPairLocals where
  deriving Inhabited

inductive errPairExit where
  | ret (v : BitVec 64)
  | br2 (v : Option (Zig.ErrName))
  | br8 (v : BitVec 64)

def errPair (p0 : Bool) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      if p0 then (do
        pure (.br2 (some "B")))
      else (do
        pure (.br2 none))) : Zig.MM errPairLocals errPairExit) with
    | .br2 v2 => (do
      let _i6 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 (⟨some 1, 0⟩ : Zig.Ptr) v2)
      let _i7 ← Zig.store (α := BitVec 64) 8 (⟨some 1, 8⟩ : Zig.Ptr) p1
      match ← ((do
        let i9 ← (letI : Zig.Enc (Option (Zig.ErrName) × BitVec 64) := Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.load (Option (Zig.ErrName) × BitVec 64) 8 (⟨some 1, 0⟩ : Zig.Ptr))
        let i10 ← pure ((i9).1)
        let i11 ← pure ((i10).isSome)
        if i11 then (do
          pure (.br8 (0 : BitVec 64)))
        else (do
          let i14 ← (letI : Zig.Enc (Option (Zig.ErrName) × BitVec 64) := Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.load (Option (Zig.ErrName) × BitVec 64) 8 (⟨some 1, 0⟩ : Zig.Ptr))
          let i15 ← pure ((i14).2)
          pure (.br8 i15))) : Zig.MM errPairLocals errPairExit) with
      | .br8 v8 => (do
        pure (.ret v8))
      | e => pure e)
    | e => pure e) : Zig.MM errPairLocals errPairExit).run' (default : errPairLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] errPair

structure fieldPtrLocals where
  deriving Inhabited

inductive fieldPtrExit where
  | ret (v : BitVec 32)

def fieldPtr (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 0⟩ : Zig.Ptr) (1 : BitVec 8)
    let _i2 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 4⟩ : Zig.Ptr) p0
    let _i3 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 8⟩ : Zig.Ptr) (2 : BitVec 8)
    let i4 ← Zig.load (BitVec 32) 4 (⟨some 0, 4⟩ : Zig.Ptr)
    let i5 ← pure (Zig.addWrap i4 (5 : BitVec 32))
    let _i6 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 4⟩ : Zig.Ptr) i5
    let i7 ← (letI : Zig.Enc (BitVec 8 × BitVec 32 × BitVec 8) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.tupleLast 12 4 8 (inferInstance : Zig.Enc (BitVec 8)))); Zig.load (BitVec 8 × BitVec 32 × BitVec 8) 4 (⟨some 0, 0⟩ : Zig.Ptr))
    let i8 ← pure ((i7).2.1)
    pure (.ret i8)) : Zig.MM fieldPtrLocals fieldPtrExit).run' (default : fieldPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] fieldPtr

structure inArrayLocals where
  deriving Inhabited

inductive inArrayExit where
  | ret (v : BitVec 64)

def inArray (p0 : BitVec 16) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 16) 2 (⟨some 2, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.store (α := BitVec 64) 8 (⟨some 2, 8⟩ : Zig.Ptr) p1
    let i4 ← pure (Zig.addWrap p0 (1 : BitVec 16))
    let _i5 ← Zig.store (α := BitVec 16) 2 (⟨some 2, 16⟩ : Zig.Ptr) i4
    let i6 ← pure (Zig.addWrap p1 (1 : BitVec 64))
    let _i7 ← Zig.store (α := BitVec 64) 8 (⟨some 2, 24⟩ : Zig.Ptr) i6
    let i8 ← pure (Zig.addWrap p0 (2 : BitVec 16))
    let _i9 ← Zig.store (α := BitVec 16) 2 (⟨some 2, 32⟩ : Zig.Ptr) i8
    let i10 ← pure (Zig.addWrap p1 (2 : BitVec 64))
    let _i11 ← Zig.store (α := BitVec 64) 8 (⟨some 2, 40⟩ : Zig.Ptr) i10
    let i12 ← (letI : Zig.Enc (Vector (BitVec 16 × BitVec 64) 3) := Zig.Enc.vectorWith 3 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))); Zig.load (Vector (BitVec 16 × BitVec 64) 3) 8 (⟨some 2, 0⟩ : Zig.Ptr))
    let i13 ← Zig.callR (Zig.vindex i12 (2 : BitVec 64))
    let i14 ← pure ((i13).1)
    let i15 ← (letI : Zig.Enc (Vector (BitVec 16 × BitVec 64) 3) := Zig.Enc.vectorWith 3 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))); Zig.load (Vector (BitVec 16 × BitVec 64) 3) 8 (⟨some 2, 0⟩ : Zig.Ptr))
    let i16 ← Zig.callR (Zig.vindex i15 (1 : BitVec 64))
    let i17 ← pure ((i16).2)
    let i18 ← Zig.intCast false false 64 i14 (safe := false)
    let i19 ← Zig.add false i18 i17
    pure (.ret i19)) : Zig.MM inArrayLocals inArrayExit).run' (default : inArrayLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] inArray

structure inStructLocals where
  deriving Inhabited

inductive inStructExit where
  | ret (v : BitVec 32)

def inStruct (p0 : BitVec 16) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 8⟩ : Zig.Ptr) (7 : BitVec 8)
    let _i3 ← Zig.store (α := BitVec 16) 2 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let _i4 ← Zig.store (α := BitVec 32) 4 (⟨some 3, 4⟩ : Zig.Ptr) p1
    let i5 ← Zig.load (Holder) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    let i6 ← pure ((i5).pair)
    let i7 ← pure ((i6).2)
    let i8 ← Zig.load (Holder) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    let i9 ← pure ((i8).pair)
    let i10 ← pure ((i9).1)
    let i11 ← Zig.intCast false false 32 i10 (safe := false)
    let i12 ← pure (Zig.subWrap i7 i11)
    let i13 ← Zig.load (Holder) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    let i14 ← pure ((i13).tag)
    let i15 ← Zig.intCast false false 32 i14 (safe := false)
    let i16 ← pure (Zig.addWrap i12 i15)
    pure (.ret i16)) : Zig.MM inStructLocals inStructExit).run' (default : inStructLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] inStruct

structure nestedLocals where
  deriving Inhabited

inductive nestedExit where
  | ret (v : BitVec 64)

def nested (p0 : BitVec 8) (p1 : BitVec 16) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i3 ← Zig.store (α := BitVec 8) 1 (⟨some 4, 0⟩ : Zig.Ptr) p0
    let _i4 ← Zig.store (α := BitVec 16) 2 (⟨some 4, 8⟩ : Zig.Ptr) p1
    let _i5 ← Zig.store (α := BitVec 64) 8 (⟨some 4, 16⟩ : Zig.Ptr) p2
    let i6 ← (letI : Zig.Enc (BitVec 8 × (BitVec 16 × BitVec 64)) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 24 8 8 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))))); Zig.load (BitVec 8 × (BitVec 16 × BitVec 64)) 8 (⟨some 4, 0⟩ : Zig.Ptr))
    let i7 ← pure ((i6).1)
    let i8 ← Zig.load (BitVec 16) 2 (⟨some 4, 8⟩ : Zig.Ptr)
    let i9 ← Zig.intCast false false 16 i7 (safe := false)
    let i10 ← Zig.add false i9 i8
    let i11 ← Zig.load (BitVec 64) 8 (⟨some 4, 16⟩ : Zig.Ptr)
    let i12 ← Zig.intCast false false 64 i10 (safe := false)
    let i13 ← Zig.add false i12 i11
    pure (.ret i13)) : Zig.MM nestedLocals nestedExit).run' (default : nestedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nested

structure optionalLocals where
  deriving Inhabited

inductive optionalExit where
  | ret (v : BitVec 64)
  | br5

def optional (p0 : BitVec 16) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 16 × BitVec 64) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.optSetSome (BitVec 16 × BitVec 64) (⟨some 5, 0⟩ : Zig.Ptr))
    let _i3 ← Zig.store (α := BitVec 16) 2 (⟨some 5, 0⟩ : Zig.Ptr) p0
    let _i4 ← Zig.store (α := BitVec 64) 8 (⟨some 5, 8⟩ : Zig.Ptr) p1
    match ← ((do
      let i6 ← (letI : Zig.Enc (Option (BitVec 16 × BitVec 64)) := Zig.Enc.optionWith (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))); Zig.load (Option (BitVec 16 × BitVec 64)) 8 (⟨some 5, 0⟩ : Zig.Ptr))
      let i7 ← pure ((i6).isSome)
      if i7 then (do
        let i9 ← Zig.optPayload i6
        let i10 ← pure ((i9).2)
        let i11 ← pure ((i9).1)
        let i12 ← Zig.intCast false false 64 i11 (safe := false)
        let i13 ← pure (Zig.subWrap i10 i12)
        pure (.ret i13))
      else (do
        pure .br5)) : Zig.MM optionalLocals optionalExit) with
    | .br5 => (do
      pure (.ret (0 : BitVec 64)))
    | e => pure e) : Zig.MM optionalLocals optionalExit).run' (default : optionalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optional

structure sliceFieldLocals where
  deriving Inhabited

inductive sliceFieldExit where
  | ret (v : BitVec 8)
  | br6

def sliceField (p0 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let _i1 ← (letI : Zig.Enc (BitVec 8 × Zig.Slice) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 24 8 8 (inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := BitVec 8 × Zig.Slice) 8 (⟨some 6, 0⟩ : Zig.Ptr) (((1 : BitVec 8), (⟨(⟨some 7, 0⟩ : Zig.Ptr), (4 : BitVec 64)⟩ : Zig.Slice)) : BitVec 8 × Zig.Slice))
    let i2 ← (letI : Zig.Enc (BitVec 8 × Zig.Slice) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 24 8 8 (inferInstance : Zig.Enc (Zig.Slice))); Zig.load (BitVec 8 × Zig.Slice) 8 (⟨some 6, 0⟩ : Zig.Ptr))
    let i3 ← pure ((i2).2)
    let i4 ← pure i3.len
    let i5 ← pure (Zig.lt false p0 i4)
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site sliceFieldLocals 9 .outOfBounds))) : Zig.MM sliceFieldLocals sliceFieldExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex i3.len p0 >>= fun _ => Zig.load (BitVec 8) 1 (i3.ptr.elem 1 p0))
      let i12 ← (letI : Zig.Enc (BitVec 8 × Zig.Slice) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 24 8 8 (inferInstance : Zig.Enc (Zig.Slice))); Zig.load (BitVec 8 × Zig.Slice) 8 (⟨some 6, 0⟩ : Zig.Ptr))
      let i13 ← pure ((i12).1)
      let i14 ← pure (Zig.addWrap i11 i13)
      pure (.ret i14))
    | e => pure e) : Zig.MM sliceFieldLocals sliceFieldExit).run' (default : sliceFieldLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sliceField

structure storeLoadLocals where
  deriving Inhabited

inductive storeLoadExit where
  | ret (v : BitVec 32)

def storeLoad (p0 : BitVec 8) (p1 : BitVec 32) (p2 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let _i4 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 4⟩ : Zig.Ptr) p1
    let _i5 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 8⟩ : Zig.Ptr) p2
    let i6 ← (letI : Zig.Enc (BitVec 8 × BitVec 32 × BitVec 8) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleCons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.tupleLast 12 4 8 (inferInstance : Zig.Enc (BitVec 8)))); Zig.load (BitVec 8 × BitVec 32 × BitVec 8) 4 (⟨some 0, 0⟩ : Zig.Ptr))
    let i7 ← pure ((i6).2.1)
    let i8 ← pure ((i6).1)
    let i9 ← Zig.intCast false false 32 i8 (safe := false)
    let i10 ← pure (Zig.addWrap i7 i9)
    let i11 ← pure ((i6).2.2)
    let i12 ← Zig.intCast false false 32 i11 (safe := false)
    let i13 ← pure (Zig.addWrap i10 i12)
    pure (.ret i13)) : Zig.MM storeLoadLocals storeLoadExit).run' (default : storeLoadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] storeLoad

structure unionPayloadLocals where
  deriving Inhabited

inductive unionPayloadExit where
  | ret (v : BitVec 64)
  | br15 (v : BitVec 16)

def unionPayload (p0 : BitVec 16) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← pure (⟨some 8, 0⟩ : Zig.Ptr)
    let i3 ← pure i2
    let i4 ← pure (some p0)
    let _i5 ← Zig.store (α := Option (BitVec 16)) 2 i3 i4
    let i6 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let _i7 ← Zig.store (α := BitVec 64) 8 i6 p1
    let _i8 ← Zig.store (α := UTag) 1 ((⟨some 8, 0⟩ : Zig.Ptr).add 16) UTag.pair
    let i9 ← Zig.load (U) 8 (⟨some 8, 0⟩ : Zig.Ptr)
    let i10 ← pure (U.tag i9)
    match i10 with
    | .pair => (do
      let i14 ← Zig.callR (U.get_pair i9)
      match ← ((do
        let i16 ← pure ((i14).1)
        let i17 ← pure ((i16).isSome)
        if i17 then (do
          let i19 ← Zig.optPayload i16
          pure (.br15 i19))
        else (do
          pure (.br15 (0 : BitVec 16)))) : Zig.MM unionPayloadLocals unionPayloadExit) with
      | .br15 v15 => (do
        let i22 ← pure ((i14).2)
        let i23 ← Zig.intCast false false 64 v15 (safe := false)
        let i24 ← Zig.add false i23 i22
        pure (.ret i24))
      | e => pure e)
    | .none => (do
      pure (.ret (0 : BitVec 64)))) : Zig.MM unionPayloadLocals unionPayloadExit).run' (default : unionPayloadLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unionPayload

end TupleMemory.V0_14_1