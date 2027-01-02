-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-models: {"assumptions":["extern:ext_visit"],"bindings":[{"contract":"CallbackModel.contract","dependencies":[],"effects":"tracked","errors":["illegal","stackOverflow"],"extern":{"library":null,"premise":"EXT-03"},"footprint":{"reads":[],"writes":[0]},"implementation":"CallbackModel.visit","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","link_libc":false,"link_mode":"static","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"},"proof":null,"signature":{"params":[{"children":[{"children":[],"layout":{"align":4,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":4,"volatile":false},"type":"Air2Lean.Ty.int false 32"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":4,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.ptr \"one\" false 0"},{"children":[],"layout":{"align":4,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":4,"volatile":false},"type":"Air2Lean.Ty.int false 32"}],"return":{"children":[],"layout":{"align":1,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":1,"volatile":false},"type":"Air2Lean.Ty.bool"}},"symbol":"extern:ext_visit","termination":"partial","trust":"assumed"}],"qualification":"selected-sequential-direct-MemM-models","schema":1}
import ZigLean

import CallbackModel


namespace Callbacks.Observers

structure Ops where
  visit : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Ops :=
  Zig.Enc.record 8 8 (fun (v : Ops) => (v.visit)) (fun t => ({ visit := t } : Ops)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Zig.Ptr)))

def air2lean_model_0_contract : Zig.External.Contract ((Zig.Ptr) × (BitVec 32)) (Bool) := _root_.CallbackModel.contract

def air2lean_model_0 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Bool) := _root_.CallbackModel.visit (p0, p1)

attribute [zig_run] air2lean_model_0

def air2lean_model_0_footprint : Zig.External.Footprint ((Zig.Ptr) × (BitVec 32)) where
  reads := fun _ => []
  writes := fun args => [Zig.External.Region.block args.1]

-- Explicit imported-model assumption; reported in air2lean-models.
axiom air2lean_model_0_evidence : air2lean_model_0_contract.Holds .«partial» [Zig.Error.illegal, Zig.Error.stackOverflow] .tracked _root_.CallbackModel.visit ∧ air2lean_model_0_contract.Respects air2lean_model_0_footprint

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: observers.ext_ops
  (Zig.Enc.encode (({ visit := (⟨some 2, 0⟩ : Zig.Ptr) } : Ops) : Ops), 8, .constGlobal),
  -- 1: observers.sum_ops
  (Zig.Enc.encode (({ visit := (⟨some 3, 0⟩ : Zig.Ptr) } : Ops) : Ops), 8, .constGlobal),
  -- 2: extern:ext_visit
  (#[.undef], 1, .constGlobal),
  -- 3: observers.sumVisit
  (#[.undef], 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure sumVisitLocals where
  deriving Inhabited

inductive sumVisitExit where
  | ret (v : Bool)

def sumVisit (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.load (BitVec 32) 4 p0
    let i3 ← pure (Zig.addWrap i2 p1)
    let _i4 ← Zig.store (α := BitVec 32) 4 p0 i3
    pure (.ret true)) : Zig.MM sumVisitLocals sumVisitExit).run' (default : sumVisitLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sumVisit

structure bothLocals where
  i : BitVec 64
  deriving Inhabited

inductive bothExit where
  | ret (v : Bool)
  | br19
  | br15
  | br34
  | br30
  | br8
  | br6
  | rep7

def both.again7 : bothExit → Bool
  | .rep7 => true
  | _ => false

def both.loop7 (p0 : Zig.Slice) (p1 : Zig.Slice) (p2 : Zig.Ptr) (p3 : Zig.Ptr) : Zig.MM bothLocals bothExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure p0.len
    let i11 ← pure (i9)
    let i12 ← pure (i10)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      match ← ((do
        let i16 ← pure ((← get).i)
        let i17 ← pure p0.len
        let i18 ← pure (Zig.lt false i16 i17)
        match ← ((do
          if i18 then (do
            pure .br19)
          else (do
            throw (.site bothLocals 22 .outOfBounds))) : Zig.MM bothLocals bothExit) with
        | .br19 => (do
          let i24 ← Zig.callM (Zig.checkIndex p0.len i16 >>= fun _ => Zig.load (BitVec 32) 4 (p0.ptr.elem 4 i16))
          let i25 ← (if p3 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callM (air2lean_model_0 p2 i24) else if p3 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (sumVisit p2 i24) else throw .illegal)
          let i26 ← pure (!i25)
          if i26 then (do
            pure (.ret false))
          else (do
            pure .br15))
        | e => pure e) : Zig.MM bothLocals bothExit) with
      | .br15 => (do
        match ← ((do
          let i31 ← pure ((← get).i)
          let i32 ← pure p1.len
          let i33 ← pure (Zig.lt false i31 i32)
          match ← ((do
            if i33 then (do
              pure .br34)
            else (do
              throw (.site bothLocals 37 .outOfBounds))) : Zig.MM bothLocals bothExit) with
          | .br34 => (do
            let i39 ← Zig.callM (Zig.checkIndex p1.len i31 >>= fun _ => Zig.load (BitVec 32) 4 (p1.ptr.elem 4 i31))
            let i40 ← (if p3 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callM (air2lean_model_0 p2 i39) else if p3 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (sumVisit p2 i39) else throw .illegal)
            let i41 ← pure (!i40)
            if i41 then (do
              pure (.ret false))
            else (do
              pure .br30))
          | e => pure e) : Zig.MM bothLocals bothExit) with
        | .br30 => (do
          let i45 ← pure ((← get).i)
          let i46 ← Zig.add false i45 (1 : BitVec 64)
          let _i47 ← modify (fun s => { s with i := i46 })
          pure .br8)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM bothLocals bothExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def both (p0 : Zig.Slice) (p1 : Zig.Slice) (p2 : Zig.Ptr) (p3 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (both.loop7 p0 p1 p2 p3) both.again7) : Zig.MM bothLocals bothExit) with
    | .br6 => (do
      pure (.ret true))
    | e => pure e) : Zig.MM bothLocals bothExit).run' (default : bothLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] both.loop7 both

structure countsLocals where
  local4 : BitVec 64
  deriving Inhabited

inductive countsExit where
  | ret (v : Bool)
  | br19
  | br10
  | br7
  | rep8

def counts.again8 : countsExit → Bool
  | .rep8 => true
  | _ => false

def counts.loop8 (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : Zig.Ptr) (i6 : BitVec 64) : Zig.MM countsLocals countsExit := do
  Zig.callM Zig.tick
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.callM (Zig.checkIndex p0.len i9 >>= fun _ => Zig.load (BitVec 32) 4 (p0.ptr.elem 4 i9))
      let i16 ← Zig.load (BitVec 32) 4 p3
      let i17 ← pure (Zig.addWrap i16 (1 : BitVec 32))
      let _i18 ← Zig.store (α := BitVec 32) 4 p3 i17
      match ← ((do
        let i20 ← (if p2 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callM (air2lean_model_0 p1 i15) else if p2 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (sumVisit p1 i15) else throw .illegal)
        let i21 ← pure (!i20)
        if i21 then (do
          pure (.ret false))
        else (do
          pure .br19)) : Zig.MM countsLocals countsExit) with
      | .br19 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM countsLocals countsExit) with
  | .br10 => (do
    let i27 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i28 ← modify (fun s => { s with local4 := i27 })
    pure .rep8)
  | e => pure e

def counts (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (p3 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0.len
    match ← ((do
      Zig.loop (counts.loop8 p0 p1 p2 p3 i6) counts.again8) : Zig.MM countsLocals countsExit) with
    | .br7 => (do
      pure (.ret true))
    | e => pure e) : Zig.MM countsLocals countsExit).run' (default : countsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] counts.loop8 counts

structure firstRefusedLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive firstRefusedExit where
  | ret (v : BitVec 64)
  | br15
  | br9
  | br6
  | rep7

def firstRefused.again7 : firstRefusedExit → Bool
  | .rep7 => true
  | _ => false

def firstRefused.loop7 (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (i5 : BitVec 64) : Zig.MM firstRefusedLocals firstRefusedExit := do
  Zig.callM Zig.tick
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.callM (Zig.checkIndex p0.len i8 >>= fun _ => Zig.load (BitVec 32) 4 (p0.ptr.elem 4 i8))
      match ← ((do
        let i16 ← (if p2 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callM (air2lean_model_0 p1 i14) else if p2 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (sumVisit p1 i14) else throw .illegal)
        let i17 ← pure (!i16)
        if i17 then (do
          pure (.ret i8))
        else (do
          pure .br15)) : Zig.MM firstRefusedLocals firstRefusedExit) with
      | .br15 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM firstRefusedLocals firstRefusedExit) with
  | .br9 => (do
    let i23 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i24 ← modify (fun s => { s with local3 := i23 })
    pure .rep7)
  | e => pure e

def firstRefused (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p0.len
    match ← ((do
      Zig.loop (firstRefused.loop7 p0 p1 p2 i5) firstRefused.again7) : Zig.MM firstRefusedLocals firstRefusedExit) with
    | .br6 => (do
      let i26 ← pure p0.len
      pure (.ret i26))
    | e => pure e) : Zig.MM firstRefusedLocals firstRefusedExit).run' (default : firstRefusedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] firstRefused.loop7 firstRefused

structure ignoresLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive ignoresExit where
  | ret
  | br9
  | br6
  | rep7

def ignores.again7 : ignoresExit → Bool
  | .rep7 => true
  | _ => false

def ignores.loop7 (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : Zig.Ptr) (i5 : BitVec 64) : Zig.MM ignoresLocals ignoresExit := do
  Zig.callM Zig.tick
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.callM (Zig.checkIndex p0.len i8 >>= fun _ => Zig.load (BitVec 32) 4 (p0.ptr.elem 4 i8))
      let _i15 ← (if p2 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callM (air2lean_model_0 p1 i14) else if p2 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (sumVisit p1 i14) else throw .illegal)
      pure .br9)
    else (do
      pure .br6)) : Zig.MM ignoresLocals ignoresExit) with
  | .br9 => (do
    let i18 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i19 ← modify (fun s => { s with local3 := i18 })
    pure .rep7)
  | e => pure e

def ignores (p0 : Zig.Slice) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p0.len
    match ← ((do
      Zig.loop (ignores.loop7 p0 p1 p2 i5) ignores.again7) : Zig.MM ignoresLocals ignoresExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM ignoresLocals ignoresExit).run' (default : ignoresLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] ignores.loop7 ignores

structure reloadedLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive reloadedExit where
  | ret (v : Bool)
  | br15
  | br9
  | br6
  | rep7

def reloaded.again7 : reloadedExit → Bool
  | .rep7 => true
  | _ => false

def reloaded.loop7 (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : Zig.Ptr) (i5 : BitVec 64) : Zig.MM reloadedLocals reloadedExit := do
  Zig.callM Zig.tick
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.callM (Zig.checkIndex p1.len i8 >>= fun _ => Zig.load (BitVec 32) 4 (p1.ptr.elem 4 i8))
      match ← ((do
        let i16 ← pure p0
        let i17 ← Zig.load (Zig.Ptr) 8 i16
        let i18 ← (if i17 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callM (air2lean_model_0 p2 i14) else if i17 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (sumVisit p2 i14) else throw .illegal)
        let i19 ← pure (!i18)
        if i19 then (do
          pure (.ret false))
        else (do
          pure .br15)) : Zig.MM reloadedLocals reloadedExit) with
      | .br15 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM reloadedLocals reloadedExit) with
  | .br9 => (do
    let i25 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i26 ← modify (fun s => { s with local3 := i25 })
    pure .rep7)
  | e => pure e

def reloaded (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p1.len
    match ← ((do
      Zig.loop (reloaded.loop7 p0 p1 p2 i5) reloaded.again7) : Zig.MM reloadedLocals reloadedExit) with
    | .br6 => (do
      pure (.ret true))
    | e => pure e) : Zig.MM reloadedLocals reloadedExit).run' (default : reloadedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] reloaded.loop7 reloaded

structure overBothLocals where
  deriving Inhabited

inductive overBothExit where
  | ret (v : Bool)
  | br3 (v : Bool)

def overBoth (p0 : Zig.Slice) (p1 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.callM (reloaded (⟨some 0, 0⟩ : Zig.Ptr) p0 p1)
    match ← ((do
      if i2 then (do
        let i5 ← Zig.callM (reloaded (⟨some 1, 0⟩ : Zig.Ptr) p0 p1)
        pure (.br3 i5))
      else (do
        pure (.br3 false))) : Zig.MM overBothLocals overBothExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM overBothLocals overBothExit).run' (default : overBothLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] overBoth

end Callbacks.Observers