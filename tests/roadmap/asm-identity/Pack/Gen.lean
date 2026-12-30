-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"generic","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["enable_select_opt","ete","fp_armv8","fuse_adrp_add","fuse_aes","neon","trbe","use_postra_scheduler"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
import ZigLean


namespace Pack

def airIsa_1453363732_block : Zig.Isa.A64.Block where
  instrs := [{ op := .bitfield .ubfm 3 7, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 1)] }, { op := .bitfield .ubfm 2 7, sz := .w, dst := some (.reg (.x 17)), srcs := [.loc (.vreg 2)] }, { op := .bitfield .bfm 27 5, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 0), .loc (.reg (.x 17))] }, { op := .bitfield .ubfm 3 7, sz := .w, dst := some (.reg (.x 17)), srcs := [.loc (.vreg 3)] }, { op := .bitfield .bfm 21 4, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 0), .loc (.reg (.x 17))] }]
  inputs := [(.vreg 1, .w8), (.vreg 2, .w8), (.vreg 3, .w8)]
  outputs := [(.vreg 0, .w32)]
  early := [.vreg 0]
  clobbers := [(.x 17)]

theorem airIsa_1453363732_wf : airIsa_1453363732_block.check = none := by decide

def airIsa_1453363732 (i0 : BitVec 8) (i1 : BitVec 8) (i2 : BitVec 8) : BitVec 32 :=
  (airIsa_1453363732_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_1453363732_block airIsa_1453363732

def airIsa_155194516_block : Zig.Isa.A64.Block where
  instrs := [{ op := .bitfield .ubfm 3 7, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 3)] }, { op := .bitfield .ubfm 2 7, sz := .w, dst := some (.reg (.x 17)), srcs := [.loc (.vreg 2)] }, { op := .bitfield .bfm 27 5, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 0), .loc (.reg (.x 17))] }, { op := .bitfield .ubfm 3 7, sz := .w, dst := some (.reg (.x 17)), srcs := [.loc (.vreg 1)] }, { op := .bitfield .bfm 21 4, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 0), .loc (.reg (.x 17))] }]
  inputs := [(.vreg 1, .w8), (.vreg 2, .w8), (.vreg 3, .w8)]
  outputs := [(.vreg 0, .w32)]
  early := [.vreg 0]
  clobbers := [(.x 17)]

theorem airIsa_155194516_wf : airIsa_155194516_block.check = none := by decide

def airIsa_155194516 (i0 : BitVec 8) (i1 : BitVec 8) (i2 : BitVec 8) : BitVec 32 :=
  (airIsa_155194516_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_155194516_block airIsa_155194516

structure bgr565Locals where
  deriving Inhabited

inductive bgr565Exit where
  | ret (v : BitVec 32)

def bgr565 (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i3 ← pure (airIsa_1453363732 p0 p1 p2)
    pure (.ret i3)) : Zig.M bgr565Locals bgr565Exit).run' (default : bgr565Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] bgr565

structure rgb565Locals where
  deriving Inhabited

inductive rgb565Exit where
  | ret (v : BitVec 32)

def rgb565 (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i3 ← pure (airIsa_155194516 p0 p1 p2)
    pure (.ret i3)) : Zig.M rgb565Locals rgb565Exit).run' (default : rgb565Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] rgb565

end Pack