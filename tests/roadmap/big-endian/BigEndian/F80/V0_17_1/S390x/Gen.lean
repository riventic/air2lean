-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch11","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["dfp_packed_conversion","dfp_zoned_conversion","distinct_ops","enhanced_dat_2","execution_hint","fast_serialization","fp_extension","high_word","interlocked_access1","load_and_trap","load_and_zero_rightmost_byte","load_store_on_cond","load_store_on_cond_2","message_security_assist_extension3","message_security_assist_extension4","message_security_assist_extension5","miscellaneous_extensions","population_count","processor_assist","reset_reference_bits_multiple","transactional_execution","vector"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace BigEndian.F80.V0_17_1.S390x

open scoped Zig.BigEndian

structure SA where
  a : BitVec 8
  f : Zig.F80
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SA :=
  Zig.Enc.record 24 8 (fun (v : SA) => (v.a, v.f)) (fun t => ({ a := t.1, f := t.2 } : SA)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (Zig.floatEncOf .big .f80 (some 8) [8, 2])))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: f80.nan_struct
  ((Zig.writeBytes (Zig.Enc.encode (({ a := (1 : BitVec 8), f := (Zig.Float.ofBits (604458298121296160031235 : BitVec 80) : Zig.F80) } : SA) : SA)) 0 ((Zig.wordsEncOf .big 80 (some 8) [8, 2]).encode (604458298121296160031235 : BitVec 80))), 1, .global),
  -- 1: f80.nan_global
  ((letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; ((Zig.wordsEncOf .big 80 (some 8) [8, 2]).encode (604458298121296160031235 : BitVec 80))), 1, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure absBitsLocals where
  deriving Inhabited

inductive absBitsExit where
  | ret (v : BitVec 80)

def absBits (p0 : BitVec 80) : Zig.Result (BitVec 80) := do
  let e ← ((do
    let i1 ← pure ((Zig.Float.ofBits p0) : Zig.F80)
    let i2 ← pure (Zig.Float.abs i1)
    let i3 ← Zig.Float.toBits? i2
    pure (.ret i3)) : Zig.M absBitsLocals absBitsExit).run' (default : absBitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] absBits

structure arrayAtLocals where
  deriving Inhabited

inductive arrayAtExit where
  | ret (v : BitVec 80)

def arrayAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 80) := do
  let e ← ((do
    let i1 ← Zig.callM ((letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; Zig.load (Zig.F80) 8 (p0.elem 16 (1 : BitVec 64))))
    let i2 ← Zig.Float.toBits? i1
    pure (.ret i2)) : Zig.MM arrayAtLocals arrayAtExit).run' (default : arrayAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] arrayAt

structure arrayItemLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive arrayItemExit where
  | ret (v : BitVec 80)

def arrayItem (p0 : BitVec 80) : Zig.MemM (BitVec 80) := do
  let s1 ← Zig.allocStack 48 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F80)
    let i3 ← pure (#v[(Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), i2, (Zig.Float.ofBits (906705893926017949499392 : BitVec 80) : Zig.F80)] : Vector (Zig.F80) 3)
    let _i4 ← (letI : Zig.Enc (Vector (Zig.F80) 3) := Zig.Enc.vectorWith 3 (Zig.floatEncOf .big .f80 (some 8) [8, 2]); Zig.store (α := Vector (Zig.F80) 3) 8 i1 i3)
    let i5 ← pure (i1)
    let i6 ← Zig.callM (arrayAt i5)
    pure (.ret i6)) : Zig.MM arrayItemLocals arrayItemExit).run' { (default : arrayItemLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] arrayItem

structure f80BytesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f80BytesExit where
  | ret (v : Vector (BitVec 8) 10)

def f80Bytes (p0 : Zig.F80) : Zig.MemM (Vector (BitVec 8) 10) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; Zig.store (α := Zig.F80) 8 i1 p0)
    let i3 ← pure (i1)
    let i4 ← Zig.load (Vector (BitVec 8) 10) 1 i3
    pure (.ret i4)) : Zig.MM f80BytesLocals f80BytesExit).run' { (default : f80BytesLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] f80Bytes

structure f80FromBytesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f80FromBytesExit where
  | ret (v : BitVec 80)

def f80FromBytes (p0 : Vector (BitVec 8) 10) : Zig.MemM (BitVec 80) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).v
    let _i2 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; Zig.store (α := Zig.F80) 8 i1 (Zig.Float.ofBits (0 : BitVec 80) : Zig.F80))
    let i3 ← pure (i1)
    let _i4 ← Zig.store (α := Vector (BitVec 8) 10) 1 i3 p0
    let i5 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; Zig.load (Zig.F80) 8 i1)
    let i6 ← Zig.Float.toBits? i5
    pure (.ret i6)) : Zig.MM f80FromBytesLocals f80FromBytesExit).run' { (default : f80FromBytesLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] f80FromBytes

structure f80OfBitsLocals where
  v : Zig.F80
  deriving Inhabited

inductive f80OfBitsExit where
  | ret (v : Zig.F80)

def f80OfBits (p0 : BitVec 80) : Zig.Result (Zig.F80) := do
  let e ← ((do
    let i2 ← pure ((Zig.Float.ofBits p0) : Zig.F80)
    let _i3 ← modify (fun s => { s with v := i2 })
    let i5 ← pure ((← get).v)
    pure (.ret i5)) : Zig.M f80OfBitsLocals f80OfBitsExit).run' (default : f80OfBitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f80OfBits

structure nanFieldLocals where
  deriving Inhabited

inductive nanFieldExit where
  | ret (v : Vector (BitVec 8) 10)

def nanField  : Zig.MemM (Vector (BitVec 8) 10) := do
  let e ← ((do
    let i0 ← Zig.load (Vector (BitVec 8) 10) 1 (⟨some 0, 0⟩ : Zig.Ptr)
    pure (.ret i0)) : Zig.MM nanFieldLocals nanFieldExit).run' (default : nanFieldLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nanField

structure nanGlobalLocals where
  deriving Inhabited

inductive nanGlobalExit where
  | ret (v : Vector (BitVec 8) 10)

def nanGlobal  : Zig.MemM (Vector (BitVec 8) 10) := do
  let e ← ((do
    let i0 ← Zig.load (Vector (BitVec 8) 10) 1 (⟨some 1, 0⟩ : Zig.Ptr)
    pure (.ret i0)) : Zig.MM nanGlobalLocals nanGlobalExit).run' (default : nanGlobalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nanGlobal

structure nanMemsetLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive nanMemsetExit where
  | ret (v : Vector (BitVec 8) 10)

def nanMemset  : Zig.MemM (Vector (BitVec 8) 10) := do
  let s0 ← Zig.allocStack 48 8
  let e ← ((do
    let i0 ← pure (← get).a
    let _i1 ← (letI : Zig.Enc (Vector (Zig.F80) 3) := Zig.Enc.vectorWith 3 (Zig.floatEncOf .big .f80 (some 8) [8, 2]); Zig.store (α := Vector (Zig.F80) 3) 8 i0 (#v[(Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80), (Zig.Float.ofBits (302245289961712575840256 : BitVec 80) : Zig.F80)] : Vector (Zig.F80) 3))
    let i2 ← pure (⟨i0, (3 : BitVec 64)⟩ : Zig.Slice)
    let _i3 ← pure i2.len
    let _i4 ← Zig.callM ((letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; letI : Zig.Enc (BitVec 80) := Zig.wordsEncOf .big 80 (some 8) [8, 2]; Zig.memset (α := BitVec 80) 8 i2.ptr i2.len (some (604458298121296160031235 : BitVec 80))))
    let i5 ← Zig.callM (Zig.ptrProject i0 (·.elem 16 (1 : BitVec 64)))
    let i6 ← pure (i5)
    let i7 ← Zig.load (Vector (BitVec 8) 10) 1 i6
    pure (.ret i7)) : Zig.MM nanMemsetLocals nanMemsetExit).run' { (default : nanMemsetLocals) with a := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] nanMemset

structure nanStoreLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive nanStoreExit where
  | ret (v : Vector (BitVec 8) 10)

def nanStore  : Zig.MemM (Vector (BitVec 8) 10) := do
  let s0 ← Zig.allocStack 16 8
  let e ← ((do
    let i0 ← pure (← get).v
    let _i1 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; Zig.store (α := Zig.F80) 8 i0 (Zig.Float.ofBits (0 : BitVec 80) : Zig.F80))
    let _i2 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; Zig.storeBytes i0 8 ((Zig.wordsEncOf .big 80 (some 8) [8, 2]).encode (604458298121296160031235 : BitVec 80)))
    let i3 ← pure (i0)
    let i4 ← Zig.load (Vector (BitVec 8) 10) 1 i3
    pure (.ret i4)) : Zig.MM nanStoreLocals nanStoreExit).run' { (default : nanStoreLocals) with v := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] nanStore

structure negBitsLocals where
  deriving Inhabited

inductive negBitsExit where
  | ret (v : BitVec 80)

def negBits (p0 : BitVec 80) : Zig.Result (BitVec 80) := do
  let e ← ((do
    let i1 ← pure ((Zig.Float.ofBits p0) : Zig.F80)
    let i2 ← pure (Zig.Float.neg i1)
    let i3 ← Zig.Float.toBits? i2
    pure (.ret i3)) : Zig.M negBitsLocals negBitsExit).run' (default : negBitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] negBits

structure optionalAtLocals where
  deriving Inhabited

inductive optionalAtExit where
  | ret (v : BitVec 80)
  | br1 (v : Zig.F80)

def optionalAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 80) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callM ((letI : Zig.Enc (Option (Zig.F80)) := Zig.Enc.optionWith (Zig.floatEncOf .big .f80 (some 8) [8, 2]); Zig.load (Option (Zig.F80)) 8 (p0.elem 24 (1 : BitVec 64))))
      let i3 ← pure ((i2).isSome)
      if i3 then (do
        let i5 ← Zig.optPayload i2
        pure (.br1 i5))
      else (do
        pure (.br1 (Zig.Float.ofBits (302259125019767858003968 : BitVec 80) : Zig.F80)))) : Zig.MM optionalAtLocals optionalAtExit) with
    | .br1 v1 => (do
      let i8 ← Zig.Float.toBits? v1
      pure (.ret i8))
    | e => pure e) : Zig.MM optionalAtLocals optionalAtExit).run' (default : optionalAtLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optionalAt

structure optionalLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive optionalExit where
  | ret (v : BitVec 80)
  | br3 (v : Option (Zig.F80))

def optional (p0 : BitVec 80) (p1 : Bool) : Zig.MemM (BitVec 80) := do
  let s2 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← pure (← get).a
    match ← ((do
      if p1 then (do
        let i5 ← pure ((Zig.Float.ofBits p0) : Zig.F80)
        let i6 ← pure (some i5)
        pure (.br3 i6))
      else (do
        pure (.br3 none))) : Zig.MM optionalLocals optionalExit) with
    | .br3 v3 => (do
      let i9 ← pure (#v[(some (Zig.Float.ofBits (302261430862777071697920 : BitVec 80) : Zig.F80)), v3] : Vector (Option (Zig.F80)) 2)
      let _i10 ← (letI : Zig.Enc (Vector (Option (Zig.F80)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.optionWith (Zig.floatEncOf .big .f80 (some 8) [8, 2])); Zig.store (α := Vector (Option (Zig.F80)) 2) 8 i2 i9)
      let i11 ← pure (i2)
      let i12 ← Zig.callM (optionalAt i11)
      pure (.ret i12))
    | e => pure e) : Zig.MM optionalLocals optionalExit).run' { (default : optionalLocals) with a := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optional

structure structAtLocals where
  deriving Inhabited

inductive structAtExit where
  | ret (v : BitVec 80)

def structAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 80) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.elem 24 (1 : BitVec 64)))
    let i2 ← pure i1
    let i3 ← (letI : Zig.Enc (Zig.F80) := Zig.floatEncOf .big .f80 (some 8) [8, 2]; Zig.load (Zig.F80) 8 i2)
    let i4 ← Zig.Float.toBits? i3
    let i5 ← Zig.callM (Zig.ptrProject p0 (·.elem 24 (1 : BitVec 64)))
    let i6 ← Zig.callM (Zig.ptrProject i5 (·.add 16))
    let i7 ← Zig.load (BitVec 8) 1 i6
    let i8 ← Zig.intCast false false 80 i7 (safe := false)
    let i9 ← pure (Zig.addWrap i4 i8)
    pure (.ret i9)) : Zig.MM structAtLocals structAtExit).run' (default : structAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] structAt

structure structFieldLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive structFieldExit where
  | ret (v : BitVec 80)

def structField (p0 : BitVec 8) (p1 : BitVec 80) : Zig.MemM (BitVec 80) := do
  let s2 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← pure ((Zig.Float.ofBits p1) : Zig.F80)
    let i4 ← pure { a := p0, f := i3 : SA }
    let i5 ← pure (#v[({ a := (1 : BitVec 8), f := (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80) } : SA), i4] : Vector (SA) 2)
    let _i6 ← Zig.store (α := Vector (SA) 2) 8 i2 i5
    let i7 ← pure (i2)
    let i8 ← Zig.callM (structAt i7)
    pure (.ret i8)) : Zig.MM structFieldLocals structFieldExit).run' { (default : structFieldLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] structField

end BigEndian.F80.V0_17_1.S390x