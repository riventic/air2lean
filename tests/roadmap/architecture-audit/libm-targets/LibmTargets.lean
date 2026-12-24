import ZigLean
/-! Regression of docs/architecture-audit/2026-12-17-libm-one-function-all-targets.md (fixed).

`X64.f64_sin` and `A64.f64_sin` are the translations of `f64_sin` in
tests/roadmap/wasm-correspondence/kernels.zig (`@bitCast(@sin(@as(f64, @bitCast(a))))`) by Zig
0.17.1, `-OReleaseSafe`, for x86_64-linux (baseline) and aarch64-macos (`apple_m1`), in the form
the translator writes since the fix: copies of `WasmCorrespondence/V0_17_1/{X64,A64}/Gen.lean`
(their `libmImpl`, `f64of` and `f64_sin`), unchanged but for the namespace. Each calls
`Zig.Float.libmCall libmImpl .sin` with its own profile's key (`BuildProfile.libmKey`), so the
routines the two targets choose from are unrelated functions.

The committed native records (`tests/roadmap/wasm-correspondence/records/0.17.1/`) differ: at
`a = 0xfc40f4899a909988` x86_64-linux (compiler_rt's `sin`) returns `0x3fe55a78a9552ffc` and
aarch64-macos (libSystem's `sin`) `0x3fe55a78a9552ffd`. `f64_sin_same`, which the kernel proved
before the fix, must fail to elaborate: `check.sh` reports `fixed` only when it is the one error of
this file. -/

namespace LibmTargets

namespace X64

/-- What computes this profile's transcendental calls (premise MTH-02). -/
def libmImpl : Zig.LibmImpl := { key := "[\"0.17.1\",\"x86_64-linux.5.10...7.2-musl\",\"musl\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]", folds := true }

structure f64ofLocals where
  deriving Inhabited

inductive f64ofExit where
  | ret (v : Zig.F64)

def f64of (p0 : BitVec 64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i1 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    pure (.ret i1)) : Zig.M f64ofLocals f64ofExit).run' (default : f64ofLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64of

structure f64_sinLocals where
  deriving Inhabited

inductive f64_sinExit where
  | ret (v : BitVec 64)

def f64_sin (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callR (f64of p0)
    let i2 ← Zig.callM (Zig.Float.libmCall libmImpl .sin i1)
    let i3 ← Zig.Float.toBits? i2
    pure (.ret i3)) : Zig.MM f64_sinLocals f64_sinExit).run' (default : f64_sinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64_sin

end X64

namespace A64

/-- What computes this profile's transcendental calls (premise MTH-02). -/
def libmImpl : Zig.LibmImpl := { key := "[\"0.17.1\",\"aarch64-macos.15.0...27.0-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"max_interleave_factor_4\",\"mpam\",\"neon\",\"no_zcz_fpr64\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr128\",\"zcm_gpr64\",\"zcz_fpr128\",\"zcz_gpr32\",\"zcz_gpr64\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]", folds := true }

structure f64ofLocals where
  deriving Inhabited

inductive f64ofExit where
  | ret (v : Zig.F64)

def f64of (p0 : BitVec 64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i1 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    pure (.ret i1)) : Zig.M f64ofLocals f64ofExit).run' (default : f64ofLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64of

structure f64_sinLocals where
  deriving Inhabited

inductive f64_sinExit where
  | ret (v : BitVec 64)

def f64_sin (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callR (f64of p0)
    let i2 ← Zig.callM (Zig.Float.libmCall libmImpl .sin i1)
    let i3 ← Zig.Float.toBits? i2
    pure (.ret i3)) : Zig.MM f64_sinLocals f64_sinExit).run' (default : f64_sinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64_sin

end A64

/-- The two translations differ in nothing but the routines they choose from: with one `LibmImpl`
they are the same function. -/
theorem f64_sin_same_of_impl (h : X64.libmImpl = A64.libmImpl) (a : BitVec 64) :
    X64.f64_sin a = A64.f64_sin a := by
  funext m
  change (X64.f64_sin a).run m = (A64.f64_sin a).run m
  simp [X64.f64_sin, A64.f64_sin, X64.f64of, A64.f64of, h, Zig.callR, Zig.callM, StateT.run'_eq]

/-- The claim the fix removes: x86_64-linux and aarch64-macos compute the same `@sin`. Before
the fix this proof closed; it must now fail (the one error of this file). -/
theorem f64_sin_same (a : BitVec 64) : X64.f64_sin a = A64.f64_sin a :=
  f64_sin_same_of_impl (by simp [X64.libmImpl, A64.libmImpl]) a

end LibmTargets
