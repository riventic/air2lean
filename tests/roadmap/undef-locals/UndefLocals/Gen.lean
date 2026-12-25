-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace UndefLocals

structure Pair where
  a : BitVec 32
  b : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pair :=
  Zig.Enc.record 8 4 (fun (v : Pair) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : Pair)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

structure branchOutLocals where
  x : Zig.Bytes (BitVec 32)
  deriving Inhabited

inductive branchOutExit where
  | ret (v : BitVec 32)
  | br3
  | br5

def branchOut (p0 : Bool) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with x := Zig.Bytes.set s.x 0 ((0 : BitVec 32) : BitVec 32) })
    match ← ((do
      let _i4 ← modify (fun s => { s with x := Zig.Bytes.setUndef (BitVec 32) s.x 0 })
      match ← ((do
        if p0 then (do
          pure .br3)
        else (do
          pure .br5)) : Zig.M branchOutLocals branchOutExit) with
      | .br5 => (do
        let _i9 ← modify (fun s => { s with x := Zig.Bytes.set s.x 0 ((5 : BitVec 32) : BitVec 32) })
        pure .br3)
      | e => pure e) : Zig.M branchOutLocals branchOutExit) with
    | .br3 => (do
      let i11 ← Zig.Bytes.get (BitVec 32) (← get).x 0
      let i12 ← pure (Zig.addWrap i11 (1 : BitVec 32))
      pure (.ret i12))
    | e => pure e) : Zig.M branchOutLocals branchOutExit).run' { (default : branchOutLocals) with x := Zig.Bytes.undef (BitVec 32) }
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] branchOut

structure condWriteLocals where
  x : Zig.Bytes (BitVec 32)
  deriving Inhabited

inductive condWriteExit where
  | ret (v : BitVec 32)
  | br3

def condWrite (p0 : Bool) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with x := Zig.Bytes.setUndef (BitVec 32) s.x 0 })
    match ← ((do
      if p0 then (do
        let _i5 ← modify (fun s => { s with x := Zig.Bytes.set s.x 0 ((5 : BitVec 32) : BitVec 32) })
        pure .br3)
      else (do
        pure .br3)) : Zig.M condWriteLocals condWriteExit) with
    | .br3 => (do
      let i8 ← Zig.Bytes.get (BitVec 32) (← get).x 0
      let i9 ← pure (Zig.addWrap i8 (1 : BitVec 32))
      pure (.ret i9))
    | e => pure e) : Zig.M condWriteLocals condWriteExit).run' { (default : condWriteLocals) with x := Zig.Bytes.undef (BitVec 32) }
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] condWrite

structure mkLocals where
  s : Zig.Bytes (Pair)
  deriving Inhabited

inductive mkExit where
  | ret (v : Zig.Bytes (Pair))

def mk  : Zig.Result (Zig.Bytes (Pair)) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with s := Zig.Bytes.setUndef (Pair) s.s 0 })
    let _i3 ← modify (fun s => { s with s := Zig.Bytes.set s.s 0 ((1 : BitVec 32) : BitVec 32) })
    let i4 ← pure (← get).s
    pure (.ret i4)) : Zig.M mkLocals mkExit).run' { (default : mkLocals) with s := Zig.Bytes.undef (Pair) }
  match e with
  | .ret v => pure v

attribute [zig_run] mk

structure copyALocals where
  deriving Inhabited

inductive copyAExit where
  | ret (v : BitVec 32)

def copyA  : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i0 ← Zig.call (mk )
    let i1 ← Zig.Bytes.get (BitVec 32) i0 0
    pure (.ret i1)) : Zig.M copyALocals copyAExit).run' (default : copyALocals)
  match e with
  | .ret v => pure v

attribute [zig_run] copyA

structure copyBLocals where
  deriving Inhabited

inductive copyBExit where
  | ret (v : BitVec 32)

def copyB  : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i0 ← Zig.call (mk )
    let i1 ← Zig.Bytes.get (BitVec 32) i0 4
    pure (.ret i1)) : Zig.M copyBLocals copyBExit).run' (default : copyBLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] copyB

structure fieldALocals where
  s : Zig.Bytes (Pair)
  deriving Inhabited

inductive fieldAExit where
  | ret (v : BitVec 32)

def fieldA  : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with s := Zig.Bytes.setUndef (Pair) s.s 0 })
    let _i3 ← modify (fun s => { s with s := Zig.Bytes.set s.s 0 ((1 : BitVec 32) : BitVec 32) })
    let i5 ← Zig.Bytes.get (BitVec 32) (← get).s 0
    pure (.ret i5)) : Zig.M fieldALocals fieldAExit).run' { (default : fieldALocals) with s := Zig.Bytes.undef (Pair) }
  match e with
  | .ret v => pure v

attribute [zig_run] fieldA

structure fieldBLocals where
  s : Zig.Bytes (Pair)
  deriving Inhabited

inductive fieldBExit where
  | ret (v : BitVec 32)

def fieldB  : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with s := Zig.Bytes.setUndef (Pair) s.s 0 })
    let _i3 ← modify (fun s => { s with s := Zig.Bytes.set s.s 0 ((1 : BitVec 32) : BitVec 32) })
    let i5 ← Zig.Bytes.get (BitVec 32) (← get).s 4
    pure (.ret i5)) : Zig.M fieldBLocals fieldBExit).run' { (default : fieldBLocals) with s := Zig.Bytes.undef (Pair) }
  match e with
  | .ret v => pure v

attribute [zig_run] fieldB

structure wholeReadLocals where
  x : Zig.Bytes (BitVec 32)
  deriving Inhabited

inductive wholeReadExit where
  | ret (v : BitVec 32)

def wholeRead  : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with x := Zig.Bytes.setUndef (BitVec 32) s.x 0 })
    let i2 ← Zig.Bytes.get (BitVec 32) (← get).x 0
    let i3 ← pure (Zig.addWrap i2 (1 : BitVec 32))
    pure (.ret i3)) : Zig.M wholeReadLocals wholeReadExit).run' { (default : wholeReadLocals) with x := Zig.Bytes.undef (BitVec 32) }
  match e with
  | .ret v => pure v

attribute [zig_run] wholeRead

structure writtenReadLocals where
  x : BitVec 32
  deriving Inhabited

inductive writtenReadExit where
  | ret (v : BitVec 32)

def writtenRead  : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with x := (0#32) })
    let _i2 ← modify (fun s => { s with x := (5 : BitVec 32) })
    let i3 ← pure ((← get).x)
    let i4 ← pure (Zig.addWrap i3 (1 : BitVec 32))
    pure (.ret i4)) : Zig.M writtenReadLocals writtenReadExit).run' (default : writtenReadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] writtenRead

end UndefLocals