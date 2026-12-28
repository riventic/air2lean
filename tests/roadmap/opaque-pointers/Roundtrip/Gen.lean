-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Roundtrip

structure VTable where
  bump : Zig.Ptr
  reset : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc VTable :=
  Zig.Enc.record 16 8 (fun (v : VTable) => (v.bump, v.reset)) (fun t => ({ bump := t.1, reset := t.2 } : VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

structure State where
  n : BitVec 32
  last : Option (Zig.ErrName)
  other : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc State :=
  Zig.Enc.record 16 8 (fun (v : State) => (v.n, v.last, v.other)) (fun t => ({ n := t.1, last := t.2.1, other := t.2.2 } : State)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 12 (Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))))))

structure Iface where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Iface :=
  Zig.Enc.record 16 8 (fun (v : Iface) => (v.userdata, v.vtable)) (fun t => ({ userdata := t.1, vtable := t.2 } : Iface)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: roundtrip.vtable
  (Zig.Enc.encode (({ bump := (⟨some 1, 0⟩ : Zig.Ptr), reset := (⟨some 2, 0⟩ : Zig.Ptr) } : VTable) : VTable), 8, .constGlobal),
  -- 1: roundtrip.bump
  (#[.undef], 1, .constGlobal),
  -- 2: roundtrip.reset
  (#[.undef], 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure bumpLocals where
  deriving Inhabited

inductive bumpExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br4
  | br11
  | br17
  | br24

def bump (p0 : Option (Zig.Ptr)) (p1 : BitVec 32) : Zig.MemM (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i3 ← pure (i2 != (0 : BitVec 64))
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site bumpLocals 7 .panic))) : Zig.MM bumpLocals bumpExit) with
    | .br4 => (do
      let i9 ← pure (i2 &&& (7 : BitVec 64))
      let i10 ← pure (i9 == (0 : BitVec 64))
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site bumpLocals 14 .panic))) : Zig.MM bumpLocals bumpExit) with
      | .br11 => (do
        let i16 ← (do Zig.callM ((p0).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap p0)
        match ← ((do
          let i18 ← pure (p1 == (0 : BitVec 32))
          if i18 then (do
            let i20 ← Zig.callM (Zig.ptrProject i16 (·.add 12))
            let _i21 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i20 (some "Busy"))
            pure (.ret (.error "Busy" : Except Zig.ErrName (BitVec 32))))
          else (do
            pure .br17)) : Zig.MM bumpLocals bumpExit) with
        | .br17 => (do
          match ← ((do
            let i25 ← pure (Zig.gt false p1 (100 : BitVec 32))
            if i25 then (do
              let i27 ← Zig.callM (Zig.ptrProject i16 (·.add 12))
              let _i28 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i27 (some "Gone"))
              pure (.ret (.error "Gone" : Except Zig.ErrName (BitVec 32))))
            else (do
              pure .br24)) : Zig.MM bumpLocals bumpExit) with
          | .br24 => (do
            let i31 ← Zig.callM (Zig.ptrProject i16 (·.add 8))
            let i32 ← Zig.load (BitVec 32) 4 i31
            let i33 ← Zig.add false i32 p1
            let _i34 ← Zig.store (α := BitVec 32) 4 i31 i33
            let i35 ← Zig.callM (Zig.ptrProject i16 (·.add 8))
            let i36 ← Zig.load (BitVec 32) 4 i35
            let i37 ← pure ((.ok i36) : Except Zig.ErrName (BitVec 32))
            pure (.ret i37))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM bumpLocals bumpExit).run' (default : bumpLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bump

structure ifaceLocals where
  local1 : Iface
  deriving Inhabited

inductive ifaceExit where
  | ret (v : Iface)

def iface (p0 : Zig.Ptr) : Zig.MemM (Iface) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← pure (some i3)
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with userdata := i4 } })
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM ifaceLocals ifaceExit).run' (default : ifaceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] iface

structure lastOfLocals where
  deriving Inhabited

inductive lastOfExit where
  | ret (v : BitVec 8)
  | br4
  | br11
  | br17 (v : Zig.ErrName)
  | br25 (v : BitVec 8)

def lastOf (p0 : Iface) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i1 ← pure ((p0).userdata)
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr i1)))
    let i3 ← pure (i2 != (0 : BitVec 64))
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site lastOfLocals 7 .panic))) : Zig.MM lastOfLocals lastOfExit) with
    | .br4 => (do
      let i9 ← pure (i2 &&& (7 : BitVec 64))
      let i10 ← pure (i9 == (0 : BitVec 64))
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site lastOfLocals 14 .panic))) : Zig.MM lastOfLocals lastOfExit) with
      | .br11 => (do
        let i16 ← (do Zig.callM ((i1).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap i1)
        match ← ((do
          let i18 ← Zig.callM (Zig.ptrProject i16 (·.add 12))
          let i19 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.load (Option (Zig.ErrName)) 2 i18)
          let i20 ← pure ((i19).isSome)
          if i20 then (do
            let i22 ← Zig.optPayload i19
            pure (.br17 i22))
          else (do
            pure (.ret (0 : BitVec 8)))) : Zig.MM lastOfLocals lastOfExit) with
        | .br17 v17 => (do
          match ← ((do
            if v17 == "Busy" then (do
              pure (.br25 (1 : BitVec 8)))
            else (do
              if v17 == "Gone" then (do
                pure (.br25 (2 : BitVec 8)))
              else (do
                throw (.site lastOfLocals 27 .panic)))) : Zig.MM lastOfLocals lastOfExit) with
          | .br25 v25 => (do
            pure (.ret v25))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM lastOfLocals lastOfExit).run' (default : lastOfLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lastOf

structure peekCodeLocals where
  deriving Inhabited

inductive peekCodeExit where
  | ret (v : BitVec 16)
  | br3
  | br10

def peekCode (p0 : Option (Zig.Ptr)) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i2 ← pure (i1 != (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site peekCodeLocals 6 .panic))) : Zig.MM peekCodeLocals peekCodeExit) with
    | .br3 => (do
      let i8 ← pure (i1 &&& (1 : BitVec 64))
      let i9 ← pure (i8 == (0 : BitVec 64))
      match ← ((do
        if i9 then (do
          pure .br10)
        else (do
          throw (.site peekCodeLocals 13 .panic))) : Zig.MM peekCodeLocals peekCodeExit) with
      | .br10 => (do
        let i15 ← (do Zig.callM ((p0).forM (fun p => Zig.checkAlign 2 p)); Zig.optPtrUnwrap p0)
        let i16 ← Zig.load (BitVec 16) 2 i15
        pure (.ret i16))
      | e => pure e)
    | e => pure e) : Zig.MM peekCodeLocals peekCodeExit).run' (default : peekCodeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] peekCode

structure resetLocals where
  deriving Inhabited

inductive resetExit where
  | ret
  | br3
  | br10

def reset (p0 : Option (Zig.Ptr)) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i2 ← pure (i1 != (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site resetLocals 6 .panic))) : Zig.MM resetLocals resetExit) with
    | .br3 => (do
      let i8 ← pure (i1 &&& (7 : BitVec 64))
      let i9 ← pure (i8 == (0 : BitVec 64))
      match ← ((do
        if i9 then (do
          pure .br10)
        else (do
          throw (.site resetLocals 13 .panic))) : Zig.MM resetLocals resetExit) with
      | .br10 => (do
        let i15 ← (do Zig.callM ((p0).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap p0)
        let i16 ← Zig.callM (Zig.ptrProject i15 (·.add 8))
        let _i17 ← Zig.store (α := BitVec 32) 4 i16 (0 : BitVec 32)
        let i18 ← pure i15
        let _i19 ← Zig.store (α := Option (Zig.Ptr)) 8 i18 p0
        let i20 ← Zig.callM (Zig.ptrProject i15 (·.add 12))
        let _i21 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i20 none)
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM resetLocals resetExit).run' (default : resetLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] reset

structure viaLocalLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive viaLocalExit where
  | ret (v : BitVec 32)
  | br9 (v : BitVec 32)

def viaLocal (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).s
    let i2 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
    let _i3 ← Zig.store (α := BitVec 32) 4 i2 (10 : BitVec 32)
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.add 12))
    let _i5 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i4 none)
    let i6 ← pure i1
    let _i7 ← Zig.store (α := Option (Zig.Ptr)) 8 i6 none
    let i8 ← Zig.callM (iface i1)
    match ← ((do
      let i10 ← pure ((i8).vtable)
      let i11 ← pure i10
      let i12 ← Zig.load (Zig.Ptr) 8 i11
      let i13 ← pure ((i8).userdata)
      let i14 ← (if i12 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (bump i13 p0) else throw .illegal)
      let i15 ← pure (Zig.isNonErr i14)
      if i15 then (do
        let i17 ← Zig.callR (Zig.unwrapPayload i14)
        pure (.br9 i17))
      else (do
        let _i19 ← Zig.callR (Zig.unwrapErr i14)
        let i20 ← Zig.callM (lastOf i8)
        let i21 ← Zig.intCast false false 32 i20 (safe := false)
        let i22 ← Zig.add false (1000 : BitVec 32) i21
        pure (.ret i22))) : Zig.MM viaLocalLocals viaLocalExit) with
    | .br9 v9 => (do
      let i24 ← pure ((i8).vtable)
      let i25 ← Zig.callM (Zig.ptrProject i24 (·.add 8))
      let i26 ← Zig.load (Zig.Ptr) 8 i25
      let i27 ← pure ((i8).userdata)
      let _i28 ← (if i26 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callM (reset i27) else throw .illegal)
      let i29 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
      let i30 ← Zig.load (BitVec 32) 4 i29
      let i31 ← Zig.add false v9 i30
      let i32 ← pure i1
      let i33 ← Zig.load (Option (Zig.Ptr)) 8 i32
      let i34 ← pure (i1)
      let i35 ← pure (some i34)
      let i36 ← Zig.callM (Zig.optPtrEqAddr i33 i35)
      let i37 ← pure (if i36 then 1 else 0 : BitVec 1)
      let i38 ← Zig.intCast false false 32 i37 (safe := false)
      let i39 ← Zig.add false i31 i38
      pure (.ret i39))
    | e => pure e) : Zig.MM viaLocalLocals viaLocalExit).run' { (default : viaLocalLocals) with s := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] viaLocal

structure viaPeekLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive viaPeekExit where
  | ret (v : BitVec 16)
  | br9

def viaPeek (p0 : BitVec 32) : Zig.MemM (BitVec 16) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).s
    let i2 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
    let _i3 ← Zig.store (α := BitVec 32) 4 i2 (0 : BitVec 32)
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.add 12))
    let _i5 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i4 none)
    let i6 ← pure i1
    let _i7 ← Zig.store (α := Option (Zig.Ptr)) 8 i6 none
    let i8 ← Zig.callM (iface i1)
    match ← ((do
      let i10 ← pure ((i8).vtable)
      let i11 ← pure i10
      let i12 ← Zig.load (Zig.Ptr) 8 i11
      let i13 ← pure ((i8).userdata)
      let i14 ← (if i12 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (bump i13 p0) else throw .illegal)
      let i15 ← pure (Zig.isNonErr i14)
      if i15 then (do
        let _i17 ← Zig.callR (Zig.unwrapPayload i14)
        pure .br9)
      else (do
        let _i19 ← Zig.callR (Zig.unwrapErr i14)
        pure .br9)) : Zig.MM viaPeekLocals viaPeekExit) with
    | .br9 => (do
      let i21 ← Zig.callM (Zig.ptrProject i1 (·.add 12))
      let i22 ← pure (some i21)
      let i23 ← Zig.callM (peekCode i22)
      pure (.ret i23))
    | e => pure e) : Zig.MM viaPeekLocals viaPeekExit).run' { (default : viaPeekLocals) with s := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] viaPeek

structure viaSeqLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive viaSeqExit where
  | ret (v : BitVec 32)
  | br9 (v : BitVec 32)
  | br21 (v : BitVec 32)
  | br36 (v : BitVec 32)

def viaSeq (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).s
    let i2 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
    let _i3 ← Zig.store (α := BitVec 32) 4 i2 (1 : BitVec 32)
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.add 12))
    let _i5 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Busy", "Gone"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i4 none)
    let i6 ← pure i1
    let _i7 ← Zig.store (α := Option (Zig.Ptr)) 8 i6 none
    let i8 ← Zig.callM (iface i1)
    match ← ((do
      let i10 ← pure ((i8).vtable)
      let i11 ← pure i10
      let i12 ← Zig.load (Zig.Ptr) 8 i11
      let i13 ← pure ((i8).userdata)
      let i14 ← (if i12 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (bump i13 (4 : BitVec 32)) else throw .illegal)
      let i15 ← pure (Zig.isNonErr i14)
      if i15 then (do
        let i17 ← Zig.callR (Zig.unwrapPayload i14)
        pure (.br9 i17))
      else (do
        let _i19 ← Zig.callR (Zig.unwrapErr i14)
        pure (.ret (2000 : BitVec 32)))) : Zig.MM viaSeqLocals viaSeqExit) with
    | .br9 v9 => (do
      match ← ((do
        let i22 ← pure ((i8).vtable)
        let i23 ← pure i22
        let i24 ← Zig.load (Zig.Ptr) 8 i23
        let i25 ← pure ((i8).userdata)
        let i26 ← (if i24 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (bump i25 p0) else throw .illegal)
        let i27 ← pure (Zig.isNonErr i26)
        if i27 then (do
          let i29 ← Zig.callR (Zig.unwrapPayload i26)
          pure (.br21 i29))
        else (do
          let _i31 ← Zig.callR (Zig.unwrapErr i26)
          let i32 ← Zig.callM (lastOf i8)
          let i33 ← Zig.intCast false false 32 i32 (safe := false)
          let i34 ← Zig.add false (1000 : BitVec 32) i33
          pure (.ret i34))) : Zig.MM viaSeqLocals viaSeqExit) with
      | .br21 v21 => (do
        match ← ((do
          let i37 ← pure ((i8).vtable)
          let i38 ← pure i37
          let i39 ← Zig.load (Zig.Ptr) 8 i38
          let i40 ← pure ((i8).userdata)
          let i41 ← (if i39 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (bump i40 (5 : BitVec 32)) else throw .illegal)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callR (Zig.unwrapPayload i41)
            pure (.br36 i44))
          else (do
            let _i46 ← Zig.callR (Zig.unwrapErr i41)
            pure (.ret (3000 : BitVec 32)))) : Zig.MM viaSeqLocals viaSeqExit) with
        | .br36 v36 => (do
          let i48 ← Zig.mul false v9 (100 : BitVec 32)
          let i49 ← Zig.mul false v21 (10 : BitVec 32)
          let i50 ← Zig.add false i48 i49
          let i51 ← Zig.add false i50 v36
          pure (.ret i51))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM viaSeqLocals viaSeqExit).run' { (default : viaSeqLocals) with s := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] viaSeq

end Roundtrip