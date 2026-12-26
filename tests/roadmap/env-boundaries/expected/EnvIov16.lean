-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
-- air2lean-models: {"assumptions":[],"bindings":[{"contract":"Zig.Env.Linux.readvContract","dependencies":[],"effects":"tracked","errors":["illegal","unspecified"],"footprint":"recorded","implementation":"Zig.Env.Linux.readv","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","link_libc":false,"link_mode":"static","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"},"proof":"Zig.Env.Linux.readvBinding","signature":{"params":[{"children":[],"layout":{"align":4,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":4,"volatile":false},"type":"Air2Lean.Ty.int true 32"},{"children":[{"children":[{"children":[{"children":[],"layout":{"align":1,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":1,"volatile":false},"type":"Air2Lean.Ty.int false 8"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":1,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.ptr \"many\" false 0"},{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[0,8],"pointer_align":null,"sentinel":false,"size":16,"volatile":false},"type":"Air2Lean.Ty.struct \"posix.iovec\" \"extern\" #[(\"base\", 0), (\"len\", 0)]"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":8,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.ptr \"many\" true 0"},{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}],"return":{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}},"symbol":"os.linux.readv","termination":"total","trust":"proved-obligation"},{"contract":"Zig.Env.Linux.writevContract","dependencies":[],"effects":"tracked","errors":["illegal","unspecified"],"footprint":"recorded","implementation":"Zig.Env.Linux.writev","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","link_libc":false,"link_mode":"static","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"},"proof":"Zig.Env.Linux.writevBinding","signature":{"params":[{"children":[],"layout":{"align":4,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":4,"volatile":false},"type":"Air2Lean.Ty.int true 32"},{"children":[{"children":[{"children":[{"children":[],"layout":{"align":1,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":1,"volatile":false},"type":"Air2Lean.Ty.int false 8"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":1,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.ptr \"many\" true 0"},{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[0,8],"pointer_align":null,"sentinel":false,"size":16,"volatile":false},"type":"Air2Lean.Ty.struct \"posix.iovec_const\" \"extern\" #[(\"base\", 0), (\"len\", 0)]"}],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":8,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.ptr \"many\" true 0"},{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}],"return":{"children":[],"layout":{"align":8,"allowzero":false,"bit_offset":0,"host_size":0,"offsets":[],"pointer_align":null,"sentinel":false,"size":8,"volatile":false},"type":"Air2Lean.Ty.int false 64"}},"symbol":"os.linux.writev","termination":"total","trust":"proved-obligation"}],"qualification":"selected-sequential-direct-MemM-models","schema":1}
import ZigLean

import ZigLean.Env.Linux

import ZigLean.Env.Linux


namespace EnvIov16

structure posix_iovec_const where
  base : Zig.Ptr
  len : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc posix_iovec_const :=
  Zig.Enc.record 16 8 (fun (v : posix_iovec_const) => (v.base, v.len)) (fun t => ({ base := t.1, len := t.2 } : posix_iovec_const)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 64))))

structure posix_iovec where
  base : Zig.Ptr
  len : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc posix_iovec :=
  Zig.Enc.record 16 8 (fun (v : posix_iovec) => (v.base, v.len)) (fun t => ({ base := t.1, len := t.2 } : posix_iovec)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 64))))

def air2lean_model_0_contract : Zig.External.Contract ((BitVec 32) × (Zig.Ptr) × (BitVec 64)) (BitVec 64) := _root_.Zig.Env.Linux.readvContract

def air2lean_model_0 (p0 : BitVec 32) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := _root_.Zig.Env.Linux.readv (p0, p1, p2)

attribute [zig_run] air2lean_model_0

theorem air2lean_model_0_evidence : air2lean_model_0_contract.Holds .total [Zig.Error.illegal, Zig.Error.unspecified] .tracked _root_.Zig.Env.Linux.readv ∧ Zig.External.Contract.Recorded _root_.Zig.Env.Linux.readv := _root_.Zig.Env.Linux.readvBinding

def air2lean_model_1_contract : Zig.External.Contract ((BitVec 32) × (Zig.Ptr) × (BitVec 64)) (BitVec 64) := _root_.Zig.Env.Linux.writevContract

def air2lean_model_1 (p0 : BitVec 32) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := _root_.Zig.Env.Linux.writev (p0, p1, p2)

attribute [zig_run] air2lean_model_1

theorem air2lean_model_1_evidence : air2lean_model_1_contract.Holds .total [Zig.Error.illegal, Zig.Error.unspecified] .tracked _root_.Zig.Env.Linux.writev ∧ Zig.External.Contract.Recorded _root_.Zig.Env.Linux.writev := _root_.Zig.Env.Linux.writevBinding

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure readvRawLocals where
  local2 : Zig.Slice
  deriving Inhabited

inductive readvRawExit where
  | ret (v : BitVec 64)

def readvRaw (p0 : BitVec 32) (p1 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := p1 })
    let i6 ← pure (((← get).local2).ptr)
    let i8 ← pure (((← get).local2).len)
    let i9 ← Zig.callM (air2lean_model_0 p0 i6 i8)
    pure (.ret i9)) : Zig.MM readvRawLocals readvRawExit).run' (default : readvRawLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] readvRaw

structure writevRawLocals where
  local2 : Zig.Slice
  deriving Inhabited

inductive writevRawExit where
  | ret (v : BitVec 64)

def writevRaw (p0 : BitVec 32) (p1 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := p1 })
    let i6 ← pure (((← get).local2).ptr)
    let i8 ← pure (((← get).local2).len)
    let i9 ← Zig.callM (air2lean_model_1 p0 i6 i8)
    pure (.ret i9)) : Zig.MM writevRawLocals writevRawExit).run' (default : writevRawLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] writevRaw

end EnvIov16