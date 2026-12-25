-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":true,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace ErrorTracing

structure lang_StackTrace where
  index : BitVec 64
  instruction_addresses : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc lang_StackTrace :=
  Zig.Enc.record 24 8 (fun (v : lang_StackTrace) => (v.index, v.instruction_addresses)) (fun t => ({ index := t.1, instruction_addresses := t.2 } : lang_StackTrace)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Slice))))

structure error_tracing_Big where
  a : Vector (BitVec 64) 6
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc error_tracing_Big :=
  Zig.Enc.record 48 8 (fun (v : error_tracing_Big) => (v.a)) (fun t => ({ a := t } : error_tracing_Big)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Vector (BitVec 64) 6)))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

structure lang_returnErrorLocals where
  deriving Inhabited

inductive lang_returnErrorExit where
  | ret
  | br5

def lang_returnError (p0 : Option (Zig.Ptr)) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.optPayload p0
    let i2 ← pure i1
    let _i3 ← Zig.loadDiscardBytes 8 8 i2
    let i4 ← Zig.optPayload p0
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.load (BitVec 64) 8 i6
      let i8 ← Zig.callM (Zig.ptrProject i4 (·.add 8))
      let i9 ← Zig.callM (Zig.ptrProject i8 (·.add 8))
      let i10 ← Zig.load (BitVec 64) 8 i9
      let i11 ← pure (i7)
      let i12 ← pure (i10)
      let i13 ← pure (Zig.lt false i11 i12)
      if i13 then (do
        let i15 ← Zig.callM (Zig.ptrProject i4 (·.add 8))
        let i16 ← pure i4
        let i17 ← Zig.load (BitVec 64) 8 i16
        let i18 ← Zig.load (Zig.Slice) 8 i15
        let i19 ← Zig.callM (Zig.checkIndex i18.len i17) >>= fun _ => Zig.callM (Zig.ptrProject i18.ptr (·.elem 8 i17))
        let i20 ← Zig.callM Zig.returnAddress
        let _i21 ← Zig.store (α := BitVec 64) 8 i19 i20
        pure .br5)
      else (do
        pure .br5)) : Zig.MM lang_returnErrorLocals lang_returnErrorExit) with
    | .br5 => (do
      let i24 ← pure i4
      let i25 ← Zig.load (BitVec 64) 8 i24
      let i26 ← Zig.add false i25 (1 : BitVec 64) (safe := false)
      let _i27 ← Zig.store (α := BitVec 64) 8 i24 i26
      pure .ret)
    | e => pure e) : Zig.MM lang_returnErrorLocals lang_returnErrorExit).run' (default : lang_returnErrorLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] lang_returnError

structure error_tracing_bigRetLocals where
  local17 : Zig.Ptr
  deriving Inhabited

inductive error_tracing_bigRetExit where
  | ret (v : Except Zig.ErrName (error_tracing_Big))
  | br5
  | br11
  | br33

def error_tracing_bigRet (p0 : BitVec 64) (p1 : Option (Zig.Ptr)) : Zig.MemM (Except Zig.ErrName (error_tracing_Big)) := do
  let s17 ← Zig.allocStack 56 8
  let e ← ((do
    let i2 ← Zig.optPayload p1
    let i3 ← pure i2
    let _i4 ← Zig.loadDiscardBytes 8 8 i3
    match ← ((do
      let i6 ← pure (p0 == (0 : BitVec 64))
      if i6 then (do
        let _i8 ← Zig.callM (lang_returnError p1)
        pure (.ret (.error "Bad" : Except Zig.ErrName (error_tracing_Big))))
      else (do
        pure .br5)) : Zig.MM error_tracing_bigRetLocals error_tracing_bigRetExit) with
    | .br5 => (do
      match ← ((do
        let i12 ← pure (p0 == (1 : BitVec 64))
        if i12 then (do
          let _i14 ← Zig.callM (lang_returnError p1)
          pure (.ret (.error "Worse" : Except Zig.ErrName (error_tracing_Big))))
        else (do
          pure .br11)) : Zig.MM error_tracing_bigRetLocals error_tracing_bigRetExit) with
      | .br11 => (do
        let i17 ← pure (← get).local17
        let i18 ← Zig.errSetOk (error_tracing_Big) 8 i17
        let i19 ← pure i18
        let i20 ← pure i19
        let _i21 ← Zig.store (α := BitVec 64) 8 i20 p0
        let i22 ← Zig.callM (Zig.ptrProject i19 (·.elem 8 (1 : BitVec 64)))
        let _i23 ← Zig.store (α := BitVec 64) 8 i22 p0
        let i24 ← Zig.callM (Zig.ptrProject i19 (·.elem 8 (2 : BitVec 64)))
        let _i25 ← Zig.store (α := BitVec 64) 8 i24 p0
        let i26 ← Zig.callM (Zig.ptrProject i19 (·.elem 8 (3 : BitVec 64)))
        let _i27 ← Zig.store (α := BitVec 64) 8 i26 p0
        let i28 ← Zig.callM (Zig.ptrProject i19 (·.elem 8 (4 : BitVec 64)))
        let _i29 ← Zig.store (α := BitVec 64) 8 i28 p0
        let i30 ← Zig.callM (Zig.ptrProject i19 (·.elem 8 (5 : BitVec 64)))
        let _i31 ← Zig.store (α := BitVec 64) 8 i30 p0
        let i32 ← (!·) <$> Zig.finiteErrIsErrAt (⟨#["Bad", "Worse"], by decide, by decide⟩ : Zig.ErrorDomain) (error_tracing_Big) 8 i17
        match ← ((do
          if i32 then (do
            pure .br33)
          else (do
            let _i36 ← Zig.callM (lang_returnError p1)
            pure .br33)) : Zig.MM error_tracing_bigRetLocals error_tracing_bigRetExit) with
        | .br33 => (do
          pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (error_tracing_Big)) := Zig.errorUnionEnc (⟨#["Bad", "Worse"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (error_tracing_Big))); Zig.load (Except Zig.ErrName (error_tracing_Big)) 8 i17))))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM error_tracing_bigRetLocals error_tracing_bigRetExit).run' { (default : error_tracing_bigRetLocals) with local17 := s17 }
  Zig.free s17
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] error_tracing_bigRet

structure error_tracing_passLocals where
  local16 : Zig.Ptr
  deriving Inhabited

inductive error_tracing_passExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br10
  | br24

def error_tracing_pass (p0 : BitVec 64) (p1 : Option (Zig.Ptr)) : Zig.MemM (Except Zig.ErrName (BitVec 64)) := do
  let s16 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← Zig.optPayload p1
    let i3 ← pure i2
    let _i4 ← Zig.loadDiscardBytes 8 8 i3
    let i5 ← Zig.callM (error_tracing_bigRet p0 p1)
    match i5 with
    | .error _ => (do
      let i7 ← Zig.callR (Zig.unwrapErr i5)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (BitVec 64))
      let i9 ← pure (Zig.isNonErr i8)
      match ← ((do
        if i9 then (do
          pure .br10)
        else (do
          let _i13 ← Zig.callM (lang_returnError p1)
          pure .br10)) : Zig.MM error_tracing_passLocals error_tracing_passExit) with
      | .br10 => (do
        pure (.ret i8))
      | e => pure e)
    | .ok v6 => (do
      let i16 ← pure (← get).local16
      let _i17 ← Zig.store (α := error_tracing_Big) 8 i16 v6
      let i18 ← pure (i16)
      let i19 ← pure i18
      let i20 ← Zig.callM (Zig.load (BitVec 64) 8 (i19.elem 8 (5 : BitVec 64)))
      let i21 ← Zig.add false i20 (1 : BitVec 64)
      let i22 ← pure ((.ok i21) : Except Zig.ErrName (BitVec 64))
      let i23 ← pure (Zig.isNonErr i22)
      match ← ((do
        if i23 then (do
          pure .br24)
        else (do
          let _i27 ← Zig.callM (lang_returnError p1)
          pure .br24)) : Zig.MM error_tracing_passLocals error_tracing_passExit) with
      | .br24 => (do
        pure (.ret i22))
      | e => pure e)) : Zig.MM error_tracing_passLocals error_tracing_passExit).run' { (default : error_tracing_passLocals) with local16 := s16 }
  Zig.free s16
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] error_tracing_pass

structure error_tracing_traceIndexLocals where
  deriving Inhabited

inductive error_tracing_traceIndexExit where
  | ret (v : BitVec 64)
  | br4 (v : Zig.Ptr)

def error_tracing_traceIndex (p0 : Option (Zig.Ptr)) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.optPayload p0
    let i2 ← pure i1
    let _i3 ← Zig.loadDiscardBytes 8 8 i2
    match ← ((do
      let i5 ← Zig.callR (Zig.optPtrIsSome p0)
      if i5 then (do
        let i7 ← Zig.optPayload p0
        pure (.br4 i7))
      else (do
        pure (.ret (99 : BitVec 64)))) : Zig.MM error_tracing_traceIndexLocals error_tracing_traceIndexExit) with
    | .br4 v4 => (do
      let i10 ← pure v4
      let i11 ← Zig.load (BitVec 64) 8 i10
      pure (.ret i11))
    | e => pure e) : Zig.MM error_tracing_traceIndexLocals error_tracing_traceIndexExit).run' (default : error_tracing_traceIndexLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] error_tracing_traceIndex

structure error_tracing_handledTwiceLocals where
  local1 : Zig.Ptr
  local2 : Zig.Ptr
  deriving Inhabited

inductive error_tracing_handledTwiceExit where
  | ret (v : BitVec 64)
  | br10 (v : BitVec 64)
  | br25 (v : BitVec 64)

def error_tracing_handledTwice (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 256 8
  let s2 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).local1
    let i2 ← pure (← get).local2
    let i3 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let i4 ← pure (⟨i1, (32 : BitVec 64)⟩ : Zig.Slice)
    let _i5 ← Zig.store (α := Zig.Slice) 8 i3 i4
    let i6 ← pure i2
    let _i7 ← Zig.store (α := BitVec 64) 8 i6 (0 : BitVec 64)
    let i8 ← pure i2
    let i9 ← Zig.load (BitVec 64) 8 i8
    match ← ((do
      let i11 ← pure (some i2)
      let i12 ← Zig.callM (error_tracing_pass p0 i11)
      let i13 ← pure (Zig.isNonErr i12)
      if i13 then (do
        let i15 ← Zig.callR (Zig.unwrapPayload i12)
        pure (.br10 i15))
      else (do
        let _i17 ← Zig.callR (Zig.unwrapErr i12)
        let i18 ← pure i2
        let _i19 ← Zig.loadDiscardBytes 8 8 i18
        let i20 ← pure i2
        let _i21 ← Zig.store (α := BitVec 64) 8 i20 i9
        pure (.br10 (7 : BitVec 64)))) : Zig.MM error_tracing_handledTwiceLocals error_tracing_handledTwiceExit) with
    | .br10 v10 => (do
      let i23 ← pure (some i2)
      let i24 ← Zig.callM (error_tracing_traceIndex i23)
      match ← ((do
        let i26 ← pure (some i2)
        let i27 ← Zig.callM (error_tracing_pass p0 i26)
        let i28 ← pure (Zig.isNonErr i27)
        if i28 then (do
          let i30 ← Zig.callR (Zig.unwrapPayload i27)
          pure (.br25 i30))
        else (do
          let _i32 ← Zig.callR (Zig.unwrapErr i27)
          let i33 ← pure i2
          let _i34 ← Zig.loadDiscardBytes 8 8 i33
          let i35 ← pure i2
          let _i36 ← Zig.store (α := BitVec 64) 8 i35 i9
          pure (.br25 (9 : BitVec 64)))) : Zig.MM error_tracing_handledTwiceLocals error_tracing_handledTwiceExit) with
      | .br25 v25 => (do
        let i38 ← Zig.add false v10 v25
        let i39 ← Zig.mul false (100 : BitVec 64) i24
        let i40 ← pure (i39)
        let i41 ← Zig.add false i38 i40
        let i42 ← pure (some i2)
        let i43 ← Zig.callM (error_tracing_traceIndex i42)
        let i44 ← Zig.mul false (10000 : BitVec 64) i43
        let i45 ← pure (i44)
        let i46 ← Zig.add false i41 i45
        pure (.ret i46))
      | e => pure e)
    | e => pure e) : Zig.MM error_tracing_handledTwiceLocals error_tracing_handledTwiceExit).run' { (default : error_tracing_handledTwiceLocals) with local1 := s1, local2 := s2 }
  Zig.free s2
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] error_tracing_handledTwice

structure error_tracing_tracedLocals where
  local1 : Zig.Ptr
  local2 : Zig.Ptr
  deriving Inhabited

inductive error_tracing_tracedExit where
  | ret (v : BitVec 64)
  | br20 (v : BitVec 64)

def error_tracing_traced (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 256 8
  let s2 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).local1
    let i2 ← pure (← get).local2
    let i3 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let i4 ← pure (⟨i1, (32 : BitVec 64)⟩ : Zig.Slice)
    let _i5 ← Zig.store (α := Zig.Slice) 8 i3 i4
    let i6 ← pure i2
    let _i7 ← Zig.store (α := BitVec 64) 8 i6 (0 : BitVec 64)
    let i8 ← pure i2
    let i9 ← Zig.load (BitVec 64) 8 i8
    let i10 ← pure (some i2)
    let i11 ← Zig.callM (error_tracing_pass p0 i10)
    let i12 ← pure (Zig.isNonErr i11)
    if i12 then (do
      let i14 ← Zig.callR (Zig.unwrapPayload i11)
      pure (.ret i14))
    else (do
      let _i16 ← Zig.callR (Zig.unwrapErr i11)
      let i17 ← pure i2
      let _i18 ← Zig.loadDiscardBytes 8 8 i17
      let i19 ← Zig.callR (Zig.unwrapErr i11)
      match ← ((do
        let i21 ← pure (i19 == "Bad")
        if i21 then (do
          pure (.br20 (1000 : BitVec 64)))
        else (do
          pure (.br20 (2000 : BitVec 64)))) : Zig.MM error_tracing_tracedLocals error_tracing_tracedExit) with
      | .br20 v20 => (do
        let i25 ← pure (some i2)
        let i26 ← Zig.callM (error_tracing_traceIndex i25)
        let i27 ← pure (i26)
        let i28 ← Zig.add false v20 i27
        let i29 ← pure i2
        let _i30 ← Zig.store (α := BitVec 64) 8 i29 i9
        pure (.ret i28))
      | e => pure e)) : Zig.MM error_tracing_tracedLocals error_tracing_tracedExit).run' { (default : error_tracing_tracedLocals) with local1 := s1, local2 := s2 }
  Zig.free s2
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] error_tracing_traced

end ErrorTracing