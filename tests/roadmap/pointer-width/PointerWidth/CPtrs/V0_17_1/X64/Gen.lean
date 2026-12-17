-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace PointerWidth.CPtrs.V0_17_1.X64

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure azAddrLocals where
  deriving Inhabited

inductive azAddrExit where
  | ret (v : BitVec 64)
  | br3

def azAddr (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0 &&& (3 : BitVec 64))
    let i2 ← pure (i1 == (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw .panic)) : Zig.MM azAddrLocals azAddrExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkAddr 4 false (p0).toNat >>= fun _ => Zig.ptrFromAddrNullable (p0).toNat)
      let i9 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i8)))
      pure (.ret i9))
    | e => pure e) : Zig.MM azAddrLocals azAddrExit).run' (default : azAddrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] azAddr

structure azManyItemLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive azManyItemExit where
  | ret (v : BitVec 8)

def azManyItem (p0 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 3 1
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure i1
    Zig.store (α := BitVec 8) 1 i2 (7 : BitVec 8)
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (1 : BitVec 64)))
    Zig.store (α := BitVec 8) 1 i4 (8 : BitVec 8)
    let i6 ← Zig.callM (Zig.ptrProject i1 (·.elem 1 (2 : BitVec 64)))
    Zig.store (α := BitVec 8) 1 i6 (9 : BitVec 8)
    let i8 ← pure (i1)
    let i9 ← Zig.callM (Zig.ptrProject i8 (·.elem 1 p0))
    let i10 ← Zig.callM (Zig.load (BitVec 8) 1 (i9.elem 1 (0 : BitVec 64)))
    pure (.ret i10)) : Zig.MM azManyItemLocals azManyItemExit).run' { (default : azManyItemLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] azManyItem

structure cAddDiffLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive cAddDiffExit where
  | ret (v : BitVec 64)

def cAddDiff (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 10 2
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure i1
    Zig.store (α := BitVec 16) 2 i2 (10 : BitVec 16)
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 2 (1 : BitVec 64)))
    Zig.store (α := BitVec 16) 2 i4 (11 : BitVec 16)
    let i6 ← Zig.callM (Zig.ptrProject i1 (·.elem 2 (2 : BitVec 64)))
    Zig.store (α := BitVec 16) 2 i6 (12 : BitVec 16)
    let i8 ← Zig.callM (Zig.ptrProject i1 (·.elem 2 (3 : BitVec 64)))
    Zig.store (α := BitVec 16) 2 i8 (13 : BitVec 16)
    let i10 ← Zig.callM (Zig.ptrProject i1 (·.elem 2 (4 : BitVec 64)))
    Zig.store (α := BitVec 16) 2 i10 (14 : BitVec 16)
    let i12 ← pure (i1)
    let i13 ← Zig.callM (Zig.ptrProject i12 (·.elem 2 p0))
    let i14 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i13)))
    let i15 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i12)))
    let i16 ← Zig.sub false i14 i15
    let i17 ← Zig.mul false i16 (100 : BitVec 64)
    let i18 ← Zig.callM (Zig.load (BitVec 16) 2 (i13.elem 2 (0 : BitVec 64)))
    let i19 ← Zig.intCast false false 64 i18 (safe := false)
    let i20 ← Zig.add false i17 i19
    pure (.ret i20)) : Zig.MM cAddDiffLocals cAddDiffExit).run' { (default : cAddDiffLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] cAddDiff

structure cCompareLocals where
  r : BitVec 8
  deriving Inhabited

inductive cCompareExit where
  | ret (v : BitVec 8)
  | br6
  | br14
  | br22

def cCompare (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i3 ← Zig.callM (Zig.ptrFromAddrNullable (p1).toNat)
    modify (fun s => { s with r := (0 : BitVec 8) })
    match ← ((do
      let i7 ← Zig.callM (Zig.ptrEqAddr i2 i3)
      if i7 then (do
        let i9 ← pure ((← get).r)
        let i10 ← pure (i9 ||| (1 : BitVec 8))
        modify (fun s => { s with r := i10 })
        pure .br6)
      else (do
        pure .br6)) : Zig.MM cCompareLocals cCompareExit) with
    | .br6 => (do
      match ← ((do
        let i15 ← Zig.callM (Zig.ptrLt i2 i3)
        if i15 then (do
          let i17 ← pure ((← get).r)
          let i18 ← pure (i17 ||| (2 : BitVec 8))
          modify (fun s => { s with r := i18 })
          pure .br14)
        else (do
          pure .br14)) : Zig.MM cCompareLocals cCompareExit) with
      | .br14 => (do
        match ← ((do
          let i23 ← Zig.callM (Zig.ptrIsNull i3)
          if i23 then (do
            let i25 ← pure ((← get).r)
            let i26 ← pure (i25 ||| (4 : BitVec 8))
            modify (fun s => { s with r := i26 })
            pure .br22)
          else (do
            pure .br22)) : Zig.MM cCompareLocals cCompareExit) with
        | .br22 => (do
          let i30 ← pure ((← get).r)
          pure (.ret i30))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM cCompareLocals cCompareExit).run' (default : cCompareLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cCompare

structure cDerefLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive cDerefExit where
  | ret (v : BitVec 32)
  | br16

def cDeref (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 12 4
  let e ← ((do
    let i1 ← pure (← get).v
    let i2 ← pure i1
    Zig.store (α := BitVec 32) 4 i2 p0
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (1 : BitVec 64)))
    let i5 ← pure (Zig.addWrap p0 (1 : BitVec 32))
    Zig.store (α := BitVec 32) 4 i4 i5
    let i7 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (2 : BitVec 64)))
    let i8 ← pure (Zig.addWrap p0 (2 : BitVec 32))
    Zig.store (α := BitVec 32) 4 i7 i8
    let i10 ← pure (i1)
    let i11 ← Zig.callM (Zig.ptrProjectNonnull i10 (·.elem 4 (1 : BitVec 64)))
    let i12 ← Zig.load (BitVec 32) 4 i11
    let i13 ← pure (Zig.addWrap i12 (10 : BitVec 32))
    Zig.store (α := BitVec 32) 4 i11 i13
    let i15 ← Zig.callM (do pure (!(← Zig.ptrIsNull i10)))
    match ← ((do
      if i15 then (do
        pure .br16)
      else (do
        throw .panic)) : Zig.MM cDerefLocals cDerefExit) with
    | .br16 => (do
      let i21 ← Zig.callM (Zig.ptrRequireNonNull i10)
      let i22 ← Zig.callM (Zig.load (BitVec 32) 4 (i10.elem 4 (2 : BitVec 64)))
      let i23 ← Zig.callM (Zig.load (BitVec 32) 4 (i10.elem 4 (1 : BitVec 64)))
      let i24 ← pure (i22 ^^^ i23)
      Zig.store (α := BitVec 32) 4 i21 i24
      let i26 ← Zig.callM (Zig.load (BitVec 32) 4 (i1.elem 4 (0 : BitVec 64)))
      let i27 ← Zig.callM (Zig.load (BitVec 32) 4 (i1.elem 4 (1 : BitVec 64)))
      let i28 ← pure (Zig.addWrap i26 i27)
      pure (.ret i28))
    | e => pure e) : Zig.MM cDerefLocals cDerefExit).run' { (default : cDerefLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cDeref

structure cFromOptionalLocals where
  deriving Inhabited

inductive cFromOptionalExit where
  | ret (v : BitVec 64)
  | br2 (v : Option (Zig.Ptr))

def cFromOptional (p0 : Bool) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      if p0 then (do
        let i4 ← Zig.callM (Zig.optPtrFromAddr (p1).toNat)
        pure (.br2 i4))
      else (do
        pure (.br2 none))) : Zig.MM cFromOptionalLocals cFromOptionalExit) with
    | .br2 v2 => (do
      let i7 ← pure (Zig.ptrOfOptional v2)
      let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i7)))
      pure (.ret i8))
    | e => pure e) : Zig.MM cFromOptionalLocals cFromOptionalExit).run' (default : cFromOptionalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cFromOptional

structure cIsNullLocals where
  deriving Inhabited

inductive cIsNullExit where
  | ret (v : Bool)

def cIsNull (p0 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i2 ← Zig.callM (Zig.ptrIsNull i1)
    pure (.ret i2)) : Zig.MM cIsNullLocals cIsNullExit).run' (default : cIsNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cIsNull

structure cSubDiffLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive cSubDiffExit where
  | ret (v : BitVec 64)
  | br17 (v : BitVec 32)

def cSubDiff (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 16 4
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure i1
    Zig.store (α := BitVec 32) 4 i2 (20 : BitVec 32)
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (1 : BitVec 64)))
    Zig.store (α := BitVec 32) 4 i4 (21 : BitVec 32)
    let i6 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (2 : BitVec 64)))
    Zig.store (α := BitVec 32) 4 i6 (22 : BitVec 32)
    let i8 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (3 : BitVec 64)))
    Zig.store (α := BitVec 32) 4 i8 (23 : BitVec 32)
    let i10 ← pure (i1)
    let i11 ← Zig.callM (Zig.ptrProject i10 (·.elem 4 (4 : BitVec 64)))
    let i12 ← Zig.callM (Zig.ptrProject i11 (·.elemSub 4 p0))
    let i13 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i11)))
    let i14 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i12)))
    let i15 ← Zig.sub false i13 i14
    let i16 ← Zig.mul false i15 (100 : BitVec 64)
    match ← ((do
      let i18 ← pure (p0)
      let i19 ← pure (i18 == (0 : BitVec 64))
      if i19 then (do
        pure (.br17 (0 : BitVec 32)))
      else (do
        let i22 ← Zig.callM (Zig.load (BitVec 32) 4 (i12.elem 4 (0 : BitVec 64)))
        pure (.br17 i22))) : Zig.MM cSubDiffLocals cSubDiffExit) with
    | .br17 v17 => (do
      let i24 ← Zig.intCast false false 64 v17 (safe := false)
      let i25 ← Zig.add false i16 i24
      pure (.ret i25))
    | e => pure e) : Zig.MM cSubDiffLocals cSubDiffExit).run' { (default : cSubDiffLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cSubDiff

structure cToOptionalLocals where
  deriving Inhabited

inductive cToOptionalExit where
  | ret (v : BitVec 64)
  | br3 (v : BitVec 64)

def cToOptional (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i2 ← Zig.callM (Zig.ptrToOptional i1)
    match ← ((do
      let i4 ← pure ((i2).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i2
        let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i6)))
        pure (.br3 i7))
      else (do
        pure (.br3 (18446744073709551615 : BitVec 64)))) : Zig.MM cToOptionalLocals cToOptionalExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM cToOptionalLocals cToOptionalExit).run' (default : cToOptionalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cToOptional

structure cUnwrapLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive cUnwrapExit where
  | ret (v : BitVec 16)
  | br6

def cUnwrap (p0 : BitVec 16) : Zig.MemM (BitVec 16) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).v
    Zig.store (α := BitVec 16) 2 i1 p0
    let i3 ← pure (i1)
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i3)))
    let i5 ← pure (i4 != (0 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw .panic)) : Zig.MM cUnwrapLocals cUnwrapExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.ptrRequireNonNull i3)
      let i12 ← Zig.load (BitVec 16) 2 i11
      let i13 ← pure (Zig.addWrap i12 (1 : BitVec 16))
      pure (.ret i13))
    | e => pure e) : Zig.MM cUnwrapLocals cUnwrapExit).run' { (default : cUnwrapLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cUnwrap

structure cWordIsNullLocals where
  deriving Inhabited

inductive cWordIsNullExit where
  | ret (v : Bool)
  | br3

def cWordIsNull (p0 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← pure (p0 &&& (3 : BitVec 64))
    let i2 ← pure (i1 == (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw .panic)) : Zig.MM cWordIsNullLocals cWordIsNullExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkAddr 4 false (p0).toNat >>= fun _ => Zig.ptrFromAddrNullable (p0).toNat)
      let i9 ← Zig.callM (Zig.ptrIsNull i8)
      pure (.ret i9))
    | e => pure e) : Zig.MM cWordIsNullLocals cWordIsNullExit).run' (default : cWordIsNullLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cWordIsNull

structure optAddrLocals where
  deriving Inhabited

inductive optAddrExit where
  | ret (v : BitVec 64)
  | br6
  | br2 (v : Option (Zig.Ptr))

def optAddr (p0 : Bool) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      if p0 then (do
        let i4 ← pure (p1 &&& (1 : BitVec 64))
        let i5 ← pure (i4 == (0 : BitVec 64))
        match ← ((do
          if i5 then (do
            pure .br6)
          else (do
            throw .panic)) : Zig.MM optAddrLocals optAddrExit) with
        | .br6 => (do
          let i11 ← Zig.callM (Zig.checkAddr 2 false (p1).toNat >>= fun _ => Zig.optPtrFromAddr (p1).toNat)
          pure (.br2 i11))
        | e => pure e)
      else (do
        pure (.br2 none))) : Zig.MM optAddrLocals optAddrExit) with
    | .br2 v2 => (do
      let i14 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr v2)))
      pure (.ret i14))
    | e => pure e) : Zig.MM optAddrLocals optAddrExit).run' (default : optAddrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optAddr

end PointerWidth.CPtrs.V0_17_1.X64