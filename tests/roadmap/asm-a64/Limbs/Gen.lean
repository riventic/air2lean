-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"generic","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["enable_select_opt","ete","fp_armv8","fuse_adrp_add","fuse_aes","neon","trbe","use_postra_scheduler"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-linux.5.10...7.2-gnu.2.31","zig_version":"0.17.1"}}
import ZigLean


namespace Limbs

def airIsa_1378607901_block : Zig.Isa.A64.Block where
  instrs := [{ op := .addSub false true (.shift .lsl 0), sz := .x, dst := some (.vreg 1), srcs := [.loc (.vreg 5), .loc (.vreg 9)] }, { op := .adcSbc false true, sz := .x, dst := some (.vreg 2), srcs := [.loc (.vreg 6), .loc (.vreg 10)] }, { op := .adcSbc false true, sz := .x, dst := some (.vreg 3), srcs := [.loc (.vreg 7), .loc (.vreg 11)] }, { op := .adcSbc false true, sz := .x, dst := some (.vreg 4), srcs := [.loc (.vreg 8), .loc (.vreg 12)] }, { op := .sel .csinc .cc, sz := .x, dst := some (.vreg 0), srcs := [.zr, .zr] }]
  inputs := [(.vreg 5, .w64), (.vreg 6, .w64), (.vreg 7, .w64), (.vreg 8, .w64), (.vreg 9, .w64), (.vreg 10, .w64), (.vreg 11, .w64), (.vreg 12, .w64)]
  outputs := [(.vreg 0, .w64), (.vreg 1, .w64), (.vreg 2, .w64), (.vreg 3, .w64), (.vreg 4, .w64)]
  early := [.vreg 1, .vreg 2, .vreg 3, .vreg 4]
  clobbers := [.nzcv]

theorem airIsa_1378607901_wf : airIsa_1378607901_block.check = none := by decide

def airIsa_1378607901 (i0 : BitVec 64) (i1 : BitVec 64) (i2 : BitVec 64) (i3 : BitVec 64) (i4 : BitVec 64) (i5 : BitVec 64) (i6 : BitVec 64) (i7 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  ((airIsa_1378607901_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128, i3.setWidth 128, i4.setWidth 128, i5.setWidth 128, i6.setWidth 128, i7.setWidth 128] 0).setWidth 64, (airIsa_1378607901_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128, i3.setWidth 128, i4.setWidth 128, i5.setWidth 128, i6.setWidth 128, i7.setWidth 128] 1).setWidth 64, (airIsa_1378607901_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128, i3.setWidth 128, i4.setWidth 128, i5.setWidth 128, i6.setWidth 128, i7.setWidth 128] 2).setWidth 64, (airIsa_1378607901_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128, i3.setWidth 128, i4.setWidth 128, i5.setWidth 128, i6.setWidth 128, i7.setWidth 128] 3).setWidth 64, (airIsa_1378607901_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128, i3.setWidth 128, i4.setWidth 128, i5.setWidth 128, i6.setWidth 128, i7.setWidth 128] 4).setWidth 64)

attribute [zig_unfold] airIsa_1378607901_block airIsa_1378607901

def airIsa_211006738_block : Zig.Isa.A64.Block where
  instrs := [{ op := .addSub true true (.shift .lsl 0), sz := .x, dst := none, srcs := [.loc (.vreg 1), .loc (.vreg 2)] }, { op := .condCmp true ⟨false, false, false, false⟩ .ge, sz := .x, dst := none, srcs := [.loc (.vreg 1), .loc (.vreg 3)] }, { op := .sel .csinc .gt, sz := .x, dst := some (.vreg 0), srcs := [.zr, .zr] }]
  inputs := [(.vreg 1, .w64), (.vreg 2, .w64), (.vreg 3, .w64)]
  outputs := [(.vreg 0, .w64)]
  early := []
  clobbers := [.nzcv]

theorem airIsa_211006738_wf : airIsa_211006738_block.check = none := by decide

def airIsa_211006738 (i0 : BitVec 64) (i1 : BitVec 64) (i2 : BitVec 64) : BitVec 64 :=
  (airIsa_211006738_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128] 0).setWidth 64

attribute [zig_unfold] airIsa_211006738_block airIsa_211006738

def airIsa_3051096560_block : Zig.Isa.A64.Block where
  instrs := [{ op := .mulAdd false, sz := .x, dst := some (.vreg 0), srcs := [.loc (.vreg 2), .loc (.vreg 3), .zr] }, { op := .mulHigh false, sz := .x, dst := some (.vreg 1), srcs := [.loc (.vreg 2), .loc (.vreg 3)] }]
  inputs := [(.vreg 2, .w64), (.vreg 3, .w64)]
  outputs := [(.vreg 0, .w64), (.vreg 1, .w64)]
  early := [.vreg 0]
  clobbers := []

theorem airIsa_3051096560_wf : airIsa_3051096560_block.check = none := by decide

def airIsa_3051096560 (i0 : BitVec 64) (i1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  ((airIsa_3051096560_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 64, (airIsa_3051096560_block.out [i0.setWidth 128, i1.setWidth 128] 1).setWidth 64)

attribute [zig_unfold] airIsa_3051096560_block airIsa_3051096560

def airIsa_3548619926_block : Zig.Isa.A64.Block where
  instrs := [{ op := .div false, sz := .w, dst := some (.reg (.x 17)), srcs := [.loc (.vreg 1), .loc (.reg (.x 9))] }, { op := .mulAdd true, sz := .w, dst := some (.vreg 0), srcs := [.loc (.reg (.x 17)), .loc (.reg (.x 9)), .loc (.vreg 1)] }]
  inputs := [(.vreg 1, .w32), (.reg (.x 9), .w32)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := [(.x 17)]

theorem airIsa_3548619926_wf : airIsa_3548619926_block.check = none := by decide

def airIsa_3548619926 (i0 : BitVec 32) (i1 : BitVec 32) : BitVec 32 :=
  (airIsa_3548619926_block.out [i0.setWidth 128, i1.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_3548619926_block airIsa_3548619926

def airIsa_4136587590_block : Zig.Isa.A64.Block where
  instrs := [{ op := .bitfield .ubfm 3 7, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 3)] }, { op := .bitfield .ubfm 2 7, sz := .w, dst := some (.reg (.x 17)), srcs := [.loc (.vreg 2)] }, { op := .bitfield .bfm 27 5, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 0), .loc (.reg (.x 17))] }, { op := .bitfield .ubfm 3 7, sz := .w, dst := some (.reg (.x 17)), srcs := [.loc (.vreg 1)] }, { op := .bitfield .bfm 21 4, sz := .w, dst := some (.vreg 0), srcs := [.loc (.vreg 0), .loc (.reg (.x 17))] }]
  inputs := [(.vreg 1, .w8), (.vreg 2, .w8), (.vreg 3, .w8)]
  outputs := [(.vreg 0, .w32)]
  early := [.vreg 0]
  clobbers := [(.x 17)]

theorem airIsa_4136587590_wf : airIsa_4136587590_block.check = none := by decide

def airIsa_4136587590 (i0 : BitVec 8) (i1 : BitVec 8) (i2 : BitVec 8) : BitVec 32 :=
  (airIsa_4136587590_block.out [i0.setWidth 128, i1.setWidth 128, i2.setWidth 128] 0).setWidth 32

attribute [zig_unfold] airIsa_4136587590_block airIsa_4136587590

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure add256Locals where
  r0 : BitVec 64
  r1 : BitVec 64
  r2 : BitVec 64
  r3 : BitVec 64
  deriving Inhabited

inductive add256Exit where
  | ret (v : BitVec 64)

def add256 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with r0 := (0#64) })
    let _i6 ← modify (fun s => { s with r1 := (0#64) })
    let _i8 ← modify (fun s => { s with r2 := (0#64) })
    let _i10 ← modify (fun s => { s with r3 := (0#64) })
    let i11 ← Zig.callM (Zig.load (BitVec 64) 8 (p1.elem 8 (0 : BitVec 64)))
    let i12 ← Zig.callM (Zig.load (BitVec 64) 8 (p1.elem 8 (1 : BitVec 64)))
    let i13 ← Zig.callM (Zig.load (BitVec 64) 8 (p1.elem 8 (2 : BitVec 64)))
    let i14 ← Zig.callM (Zig.load (BitVec 64) 8 (p1.elem 8 (3 : BitVec 64)))
    let i15 ← Zig.callM (Zig.load (BitVec 64) 8 (p2.elem 8 (0 : BitVec 64)))
    let i16 ← Zig.callM (Zig.load (BitVec 64) 8 (p2.elem 8 (1 : BitVec 64)))
    let i17 ← Zig.callM (Zig.load (BitVec 64) 8 (p2.elem 8 (2 : BitVec 64)))
    let i18 ← Zig.callM (Zig.load (BitVec 64) 8 (p2.elem 8 (3 : BitVec 64)))
    let a19 := airIsa_1378607901 i11 i12 i13 i14 i15 i16 i17 i18
    let i19 ← pure a19.1
    let _i19 ← modify (fun s => { s with r0 := a19.2.1 })
    let _i19 ← modify (fun s => { s with r1 := a19.2.2.1 })
    let _i19 ← modify (fun s => { s with r2 := a19.2.2.2.1 })
    let _i19 ← modify (fun s => { s with r3 := a19.2.2.2.2 })
    let i20 ← pure p0
    let i21 ← pure ((← get).r0)
    let _i22 ← Zig.store (α := BitVec 64) 8 i20 i21
    let i23 ← Zig.callM (Zig.ptrProject p0 (·.elem 8 (1 : BitVec 64)))
    let i24 ← pure ((← get).r1)
    let _i25 ← Zig.store (α := BitVec 64) 8 i23 i24
    let i26 ← Zig.callM (Zig.ptrProject p0 (·.elem 8 (2 : BitVec 64)))
    let i27 ← pure ((← get).r2)
    let _i28 ← Zig.store (α := BitVec 64) 8 i26 i27
    let i29 ← Zig.callM (Zig.ptrProject p0 (·.elem 8 (3 : BitVec 64)))
    let i30 ← pure ((← get).r3)
    let _i31 ← Zig.store (α := BitVec 64) 8 i29 i30
    pure (.ret i19)) : Zig.MM add256Locals add256Exit).run' (default : add256Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] add256

structure betweenLocals where
  deriving Inhabited

inductive betweenExit where
  | ret (v : BitVec 64)

def between (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i3 ← pure (airIsa_211006738 p0 p1 p2)
    pure (.ret i3)) : Zig.M betweenLocals betweenExit).run' (default : betweenLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] between

structure mul128Locals where
  lo : BitVec 64
  hi : BitVec 64
  deriving Inhabited

inductive mul128Exit where
  | ret

def mul128 (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with lo := (0#64) })
    let _i6 ← modify (fun s => { s with hi := (0#64) })
    let a7 := airIsa_3051096560 p1 p2
    let _i7 ← modify (fun s => { s with lo := a7.1 })
    let _i7 ← modify (fun s => { s with hi := a7.2 })
    let i8 ← pure p0
    let i9 ← pure ((← get).lo)
    let _i10 ← Zig.store (α := BitVec 64) 8 i8 i9
    let i11 ← Zig.callM (Zig.ptrProject p0 (·.elem 8 (1 : BitVec 64)))
    let i12 ← pure ((← get).hi)
    let _i13 ← Zig.store (α := BitVec 64) 8 i11 i12
    pure .ret) : Zig.MM mul128Locals mul128Exit).run' (default : mul128Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] mul128

structure rem32Locals where
  deriving Inhabited

inductive rem32Exit where
  | ret (v : BitVec 32)

def rem32 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (airIsa_3548619926 p0 p1)
    pure (.ret i2)) : Zig.M rem32Locals rem32Exit).run' (default : rem32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] rem32

structure rgb565Locals where
  deriving Inhabited

inductive rgb565Exit where
  | ret (v : BitVec 32)

def rgb565 (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i3 ← pure (airIsa_4136587590 p0 p1 p2)
    pure (.ret i3)) : Zig.M rgb565Locals rgb565Exit).run' (default : rgb565Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] rgb565

end Limbs