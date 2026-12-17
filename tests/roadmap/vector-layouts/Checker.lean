import Air2Lean
import Air2Lean.Check
open Air2Lean

/-! L09 checker controls: a vector with non-byte (`u9`) or ABI-padded (`u24`, `f80`) lanes is a
memory type only for an AIR file whose schema-12 profile names the LLVM backend, with the
bit-packed size and alignment, or the self-hosted x86_64 backend, with the element-stride size
and the alignment of the profile CPU's features (`x86VecSize`), or the C backend on x86_64-linux
in Debug and ReleaseSafe, as the array `[n]T` (`Zig.VecStride.array`, a `bool` lane a byte;
padded integer lanes rejected); any other C-backend profile rejects every vector in memory, and
byte-strided lanes keep their byte-stride layout elsewhere. A lane
pointer (`vector_index`) into an integer, float or `bool` vector becomes a bit-pointer into the
vector's integer only for an LLVM profile on a target with a vector-layouts probe
(`Target.lanePtrProbe`: x86_64-linux, aarch64-macos, aarch64-linux, s390x-linux, mips64-linux;
the big-endian ones in `tests/roadmap/big-endian/vector_lanes.zig`), and for the self-hosted
x86_64 backend (every CPU) on x86_64-linux the vector's address with the lane's cell at the
element stride (a `bool` lane the bit-pointer); runtime lane pointers, other backends and other
targets stay rejected (a runtime-index lane store is `vector_store_elem`,
`tests/roadmap/lang-long-tail`, `strided_runtime.zig`).

    lake env lean --run tests/roadmap/vector-layouts/Checker.lean -/

private def require (test : Bool) (why : String) : IO Unit :=
  unless test do throw (IO.userError why)

private def types : Array Ty := #[
  .int false 9, .vector 4 0, .ptr "one" false 1,       -- 0..2: u9, @Vector(4, u9), *@Vector(4, u9)
  .int false 32, .vector 4 3, .ptr "one" false 4,      -- 3..5: u32, @Vector(4, u32), *@Vector(4, u32)
  .float 80, .vector 2 6,                              -- 6..7: f80, @Vector(2, f80)
  .int false 24, .vector 3 8,                          -- 8..9: u24, @Vector(3, u24)
  .int false 0, .vector 4 10,                          -- 10..11: u0, @Vector(4, u0)
  .ptr "one" false 0, .bool, .vector 5 13,             -- 12: &v[2] of u9x4; 13..14: bool, @Vector(5, bool)
  .ptr "one" false 14, .ptr "one" false 13,            -- 15: *@Vector(5, bool); 16: &v[3] of bool5
  .ptr "one" false 6, .ptr "one" false 0,              -- 17: &v[1] of f80x2; 18: runtime lane of u9x4
  .ptr "one" false 3,                                  -- 19: &v[1] of u32x4 as Zig 0.17.1 types it
  .int false 192, .vector 2 20]                        -- 20..21: u192, @Vector(2, u192)

/-- The compiler's (LLVM backend) sizes and alignments, as the exporter writes them. -/
private def exported : Array Layout := #[
  {size := some 2, align := some 2}, {size := some 8, align := some 8},
  {size := some 8, align := some 8, ptrAlign := some 8},
  {size := some 4, align := some 4}, {size := some 16, align := some 16},
  {size := some 8, align := some 8, ptrAlign := some 16},
  {size := some 16, align := some 16}, {size := some 32, align := some 32},
  {size := some 4, align := some 4}, {size := some 16, align := some 16},
  {size := some 0, align := some 1}, {size := some 0, align := some 1},
  {size := some 8, align := some 8, ptrAlign := some 2, hostSize := 4, vectorIndex := some 2,
    vectorIndexExported := true},
  {size := some 1, align := some 1}, {size := some 1, align := some 1},
  {size := some 8, align := some 8, ptrAlign := some 1},
  {size := some 8, align := some 8, ptrAlign := some 1, hostSize := 5, vectorIndex := some 3,
    vectorIndexExported := true},
  {size := some 8, align := some 8, ptrAlign := some 16, hostSize := 2, vectorIndex := some 1,
    vectorIndexExported := true},
  {size := some 8, align := some 8, ptrAlign := some 2, hostSize := 4, runtimeLane := true,
    vectorIndexExported := true},
  {size := some 8, align := some 8, ptrAlign := some 16, hostSize := 4, vectorIndex := some 1,
    vectorIndexExported := true},
  {size := some 32, align := some 16}, {size := some 64, align := some 64}]

private def raw (backend : String) (schema : Nat := 12)
    (targetTriple : String := "x86_64-linux.5.10...6.19-musl") (version : ZigVersion := .v0_16_0)
    (layouts : Array Layout := exported) (features : Array String := #[])
    (buildMode : String := "unverified") :
    Raw.RawFunc :=
  { schema, version? := some version, name := "probe.f", params := #[], ret := 3, body := #[],
    types, layouts, globals := #[],
    profile := { name := "abi64-le-v1", schema, zigVersion := toString version, backend, targetTriple,
                 features, buildMode } }

private def funcOf (backend : String) (schema : Nat := 12)
    (targetTriple : String := "x86_64-linux.5.10...6.19-musl") (version : ZigVersion := .v0_16_0)
    (layouts : Array Layout := exported) (features : Array String := #[])
    (buildMode : String := "unverified") : IO Func := do
  match normalizeCanonical (raw backend schema targetTriple version layouts features buildMode) with
  | .ok f => pure f
  | .error e => throw (IO.userError e)

private def layoutsOf (backend : String) (schema : Nat := 12)
    (targetTriple : String := "x86_64-linux.5.10...6.19-musl") (version : ZigVersion := .v0_16_0)
    (layouts : Array Layout := exported) (features : Array String := #[])
    (buildMode : String := "unverified") : IO (Array Layout) :=
  (·.layouts) <$> funcOf backend schema targetTriple version layouts features buildMode

/-- The C backend's sizes and alignments (`probe_strided.zig` with `-ofmt=c`,
`stage2-c-x86_64-linux.txt`): the array `[n]T`, a `bool` lane in a byte. -/
private def cExported : Array Layout :=
  exported
    |>.set! 1 {size := some 8, align := some 2}     -- u9x4: 4 × 2 bytes
    |>.set! 4 {size := some 16, align := some 4}    -- u32x4
    |>.set! 7 {size := some 32, align := some 16}   -- f80x2: 2 × 16 bytes
    |>.set! 9 {size := some 12, align := some 4}    -- u24x3: 3 × 4 bytes
    |>.set! 14 {size := some 5, align := some 1}    -- bool5: 5 bytes

/-- The self-hosted x86_64 backend's sizes and alignments at the baseline CPU
(`probe_strided.zig`): integer and float lanes at their ABI stride, padded to 16 bytes. -/
private def x86Exported : Array Layout :=
  exported
    |>.set! 1 {size := some 16, align := some 16}   -- u9x4: 4 × 2 bytes
    |>.set! 7 {size := some 32, align := some 16}   -- f80x2: 2 × 16 bytes
    |>.set! 9 {size := some 16, align := some 16}   -- u24x3: 3 × 4 bytes
    |>.set! 11 {size := some 0, align := some 1}    -- u0x4

private def accepts (layouts : Array Layout) (id : TyId) : Bool :=
  (checkMemTy "probe.f" types layouts 0 id).toOption.isSome

private def laneCx (layouts : Array Layout) (pty : TyId) : CheckCtx :=
  { fnName := "probe.f", types, layouts, instTys := #[(0, pty)], places := #[] }

private def tyOk (layouts : Array Layout) (id : TyId) : Bool :=
  (checkTy "probe.f" types layouts 0 id).toOption.isSome

def main : IO Unit := do
  let llvm ← layoutsOf "stage2_llvm"
  require ([1, 4, 7, 9, 11, 14].all fun i => llvm[i]!.packedLanes) "LLVM vector layouts are not marked bit-packed"
  require ([0, 2, 3, 5, 6, 8, 10, 13, 15, 18].all fun i => !llvm[i]!.packedLanes)
    "a non-vector layout is marked"
  require (modelLayout types llvm 1 == .ok (8, 8)) "u9x4: bit-packed 36 bits, 8 bytes"
  require (modelLayout types llvm 9 == .ok (16, 16)) "u24x3: bit-packed 72 bits, 16 bytes"
  require (modelLayout types llvm 7 == .ok (32, 32)) "f80x2: bit-packed 160 bits, 32 bytes"
  require (modelLayout types llvm 4 == .ok (16, 16)) "u32x4: byte lanes, 16 bytes"
  require ([1, 4, 7, 9].all (accepts llvm)) "an LLVM vector layout is rejected"
  require (!accepts llvm 11) "a vector of u0 lanes in memory is accepted"
  -- A size the model does not produce (another backend's byte-strided u9 lanes) fails closed.
  require (!accepts (llvm.set! 1 {llvm[1]! with size := some 16, align := some 16}) 1)
    "a u9x4 with a 16-byte exported layout is accepted"
  IO.println "LLVM-profile bit-packed vector layouts accepted"
  let legacy ← layoutsOf "unverified" 11
  require ([1, 7, 9].all fun i => !accepts legacy i) "unverified: a non-byte-lane vector is accepted"
  require (accepts legacy 4) "unverified: the byte-lane u32x4 vector is rejected"
  IO.println "legacy profiles reject non-byte lanes, keep byte lanes"
  -- The C backend on x86_64-linux in Debug and ReleaseSafe, every version
  -- (`Dialect.arrayVectorLanes`): the array `[n]T` (`Zig.VecStride.array`), a `bool` lane a byte.
  for version in ZigVersion.all do
    for mode in ["Debug", "ReleaseSafe"] do
      let c ← layoutsOf "stage2_c" (layouts := cExported) (version := version) (buildMode := mode)
      require ([1, 4, 7, 9, 11, 14].all fun i => c[i]!.stridedLanes && c[i]!.arrayLanes &&
          !c[i]!.packedLanes && !c[i]!.unprobedLanes && !c[i]!.x86Avx)
        s!"stage2_c {version} {mode}: a vector layout is not the array rule"
      require (modelLayout types c 4 == .ok (16, 4) && modelLayout types c 7 == .ok (32, 16) &&
          modelLayout types c 14 == .ok (5, 1) && modelLayout types c 1 == .ok (8, 2) &&
          modelLayout types c 9 == .ok (12, 4))
        s!"stage2_c {version} {mode}: a vector is not n * @sizeOf(T) at the lane's alignment"
      require ([1, 4, 7, 9, 14].all (accepts c)) s!"stage2_c {version} {mode}: a layout is rejected"
      require (!accepts c 11) s!"stage2_c {version} {mode}: a vector of u0 lanes is accepted"
      -- The LLVM sizes on a C profile fail closed.
      let cllvm ← layoutsOf "stage2_c" (version := version) (buildMode := mode)
      require ([1, 4, 7, 9, 14].all fun i => !accepts cllvm i)
        s!"stage2_c {version} {mode}: an LLVM-size vector is accepted"
      -- The array's lanes are its bytes: a padded lane fails a representation cast, and a `bool`
      -- lane is a whole byte (`reprBitSize`).
      require ((reprBitSize types c 1).toOption.isNone && (reprBitSize types c 7).toOption.isNone &&
          reprBitSize types c 4 == .ok 128 && reprBitSize types c 14 == .ok 40)
        s!"stage2_c {version} {mode}: a representation cast's bit size is not the array's"
      -- An integer with padding bits stays rejected in memory (`Dialect.intPadding` is unknown
      -- for this backend, `checkPaddedStorage`), also as a vector lane.
      let f ← funcOf "stage2_c" (layouts := cExported) (version := version) (buildMode := mode)
      require (f.dialect.intPadding == .unknown && storesPaddedInt types c 1 &&
          storesPaddedInt types c 9 && !storesPaddedInt types c 4 && !storesPaddedInt types c 14)
        s!"stage2_c {version} {mode}: a vector of padded integer lanes in memory is accepted"
      -- Only at an element stride: a vector without a stride layout (bit-packed lanes, or a
      -- legacy profile's, which `modelLayout` decides) holds no padded integer.
      require (!storesPaddedInt types #[] 1 && !storesPaddedInt types #[] 9)
        s!"stage2_c {version} {mode}: a vector without an element stride counts as padded storage"
      -- No lane pointer: the C backend's have no translated evidence.
      require ([12, 16, 17, 19].all fun i => !tyOk c i) s!"stage2_c {version} {mode}: a lane pointer is accepted"
  -- Every other C-backend cell fails closed (`Dialect.vectorLayoutUnprobed`): ReleaseFast,
  -- ReleaseSmall, no build mode, another target.
  for (mode, triple) in [("ReleaseFast", "x86_64-linux.5.10...6.19-musl"),
      ("ReleaseSmall", "x86_64-linux.5.10...6.19-musl"), ("unverified", "x86_64-linux.5.10...6.19-musl"),
      ("Debug", "aarch64-macos.13.0...15.0-none"), ("Debug", "aarch64-linux.6.8...6.8-gnu.2.39")] do
    for layouts in [cExported, exported] do
      let c ← layoutsOf "stage2_c" (layouts := layouts) (buildMode := mode) (targetTriple := triple)
      require ([1, 4, 7, 9, 11, 14].all fun i => c[i]!.unprobedLanes && !c[i]!.stridedLanes &&
          !accepts c i)
        s!"stage2_c {mode} {triple}: a vector in memory is accepted"
  IO.println "stage2_c array vector layouts accepted on x86_64-linux Debug/ReleaseSafe, rejected elsewhere"
  -- The self-hosted x86_64 backend at the baseline CPU: every lane at its ABI stride
  -- (`Vec.stridedEnc`), `bool` lanes bit-packed (`Vec.x86BoolEnc`).
  let x86 ← layoutsOf "stage2_x86_64" (layouts := x86Exported)
  require ([1, 4, 7, 9, 11, 14].all fun i => x86[i]!.stridedLanes && !x86[i]!.packedLanes)
    "stage2_x86_64 vector layouts are not marked element-stride"
  require (!x86[3]!.stridedLanes && !llvm[1]!.stridedLanes) "a non-x86 or non-vector layout is marked"
  require (modelLayout types x86 1 == .ok (16, 16)) "stage2_x86_64 u9x4: 2-byte stride, 16 bytes"
  require (modelLayout types x86 7 == .ok (32, 16)) "stage2_x86_64 f80x2: 16-byte stride, align 16"
  require (modelLayout types x86 14 == .ok (1, 1)) "stage2_x86_64 bool5: one byte"
  require ([1, 4, 7, 9, 14].all (accepts x86)) "a stage2_x86_64 vector layout is rejected"
  require (!accepts x86 11) "stage2_x86_64: a vector of u0 lanes in memory is accepted"
  -- The LLVM sizes on a stage2_x86_64 profile fail closed.
  let x86llvm ← layoutsOf "stage2_x86_64"
  require ([1, 7].all fun i => !accepts x86llvm i) "stage2_x86_64: an LLVM-size vector is accepted"
  -- A ≤0.16 representation cast reads a padded lane's padding at this stride: rejected.
  require ((reprBitSize types x86 1).toOption.isNone && (reprBitSize types x86 7).toOption.isNone)
    "stage2_x86_64: a representation cast of padded lanes is accepted"
  require (reprBitSize types x86 4 == .ok 128 && reprBitSize types x86 14 == .ok 5)
    "stage2_x86_64: a representation cast of byte or bool lanes is rejected"
  -- With AVX a vector of more than 16 bytes is 32-byte aligned (`x86VecAlign`): `f80x2` (32
  -- bytes) as the AVX export gives it is accepted, the baseline export's alignment is not.
  let avxExported := x86Exported.set! 7 {size := some 32, align := some 32}
  let avx ← layoutsOf "stage2_x86_64" (layouts := avxExported) (features := #["sse2", "avx"])
  require ([1, 4, 7, 9, 14].all fun i => avx[i]!.stridedLanes && avx[i]!.x86Avx && accepts avx i)
    "stage2_x86_64 with AVX: an element-stride vector is rejected"
  require (modelLayout types avx 7 == .ok (32, 32) && modelLayout types avx 1 == .ok (16, 16))
    "stage2_x86_64 with AVX: f80x2 is not 32-byte aligned, or u9x4 is not 16"
  let avxBaseline ← layoutsOf "stage2_x86_64" (layouts := x86Exported) (features := #["sse2", "avx"])
  require (!accepts avxBaseline 7) "stage2_x86_64 with AVX: a 16-byte aligned f80x2 is accepted"
  require (!x86[7]!.x86Avx && !x86[7]!.x86BoolAvx && !x86[7]!.x86Avx512f)
    "stage2_x86_64 baseline: a vector carries an AVX feature"
  -- The `bool` rule's feature: AVX2 in Zig 0.14.1, AVX later (`ZigVersion.x86BoolVecAvx2`).
  for (version, features, boolAvx) in [(.v0_14_1, #["avx"], false), (.v0_14_1, #["avx", "avx2"], true),
      (.v0_15_2, #["avx"], true), (.v0_17_1, #["avx"], true), (.v0_17_1, #[], false)] do
    let l ← layoutsOf "stage2_x86_64" (layouts := avxExported) (version := version) (features := features)
    require (l[14]!.x86BoolAvx == boolAvx) s!"{version} {features}: the bool rule's feature is not {boolAvx}"
  let avx512 ← layoutsOf "stage2_x86_64" (layouts := avxExported)
    (features := #["avx", "avx2", "avx512f"])
  require (avx512[7]!.x86Avx512f && !avx[7]!.x86Avx512f && !llvm[7]!.x86Avx)
    "stage2_x86_64: AVX-512F is not carried to the vector layouts, or another profile carries it"
  IO.println "stage2_x86_64 element-stride vector layouts accepted at the CPU's alignment"
  -- A pointer to a lane: an item pointer for byte lanes only.
  require ((laneCx llvm 5).itemAccess 0 (.inst 0) |>.toOption.isSome) "u32 lane pointer rejected"
  require ((laneCx llvm 2).itemAccess 0 (.inst 0) |>.toOption.isNone) "u9 lane pointer accepted"
  IO.println "item pointers: byte lanes accepted, bit-packed lanes rejected"
  -- A lane fills its ABI size under the target's alignment cap (`fillsAbiSize`, `modelLayout`):
  -- a `u192` takes 24 bytes where integers align to 8 (s390x, every version; mips64 at 0.14.1),
  -- 32 where they align to 16 (x86_64, mips64 from 0.15). Its vector is byte-strided, and the
  -- integer has no padding bits, only there.
  for (triple, version, capped) in [("s390x-linux.5.10...6.19-musl", ZigVersion.v0_16_0, true),
      ("mips64-linux.5.10...6.19-muslabi64", .v0_14_1, true),
      ("mips64-linux.5.10...6.19-muslabi64", .v0_15_2, false),
      ("x86_64-linux.5.10...6.19-musl", .v0_16_0, false)] do
    let l ← layoutsOf "stage2_llvm" 12 triple version
    require (modelSize? types l 20 == some (if capped then 24 else 32))
      s!"{triple} {version}: u192's ABI size is not the capped one"
    require (byteStridedLane types l 20 == capped && storesPaddedInt types l 20 == !capped &&
        fillsAbiSize types l 20 == capped)
      s!"{triple} {version}: u192 lanes are byte-strided, or u192 is unpadded, off the cap"
  IO.println "capped ABI sizes: u192 lanes byte-strided where integers align to 8"
  -- Lane pointers (`vector_index`): bit-pointers into the vector's integer.
  let u9 := llvm[12]!
  require (u9.laneBitPtr && u9.hostSize == 5 && u9.bitOffset == 18) "u9x4 lane 2: 5 host bytes, bit 18"
  let b5 := llvm[16]!
  require (b5.laneBitPtr && b5.hostSize == 1 && b5.bitOffset == 3) "bool5 lane 3: 1 host byte, bit 3"
  require (tyOk llvm 12 && tyOk llvm 16) "an integer or bool lane pointer is rejected"
  -- An `f80` lane is its 80 bits (`Zig.Packed (Float fmt)`): lane 1 of f80x2 at bit 80.
  let f80 := llvm[17]!
  require (tyOk llvm 17 && f80.laneBitPtr && f80.hostSize == 20 && f80.bitOffset == 80)
    "f80x2 lane 1: 20 host bytes, bit 80"
  require (!tyOk llvm 18 && !llvm[18]!.laneBitPtr) "a runtime lane pointer is accepted"
  let lane (cx : CheckCtx) (ty : TyId) (k : Int) := (cx.lanePtr 0 ty (.inst 0) (.int 3 k)).toOption.isSome
  require (lane (laneCx llvm 2) 12 2 && lane (laneCx llvm 15) 16 3) "&v[i] with its own lane is rejected"
  require (!lane (laneCx llvm 2) 12 1) "&v[1] typed as lane 2 is accepted"
  require (!lane (laneCx llvm 15) 12 2) "a u9 lane pointer into a bool vector is accepted"
  require (!lane (laneCx llvm 5) 12 2) "a u9 lane pointer into a u32 vector is accepted"
  require ((laneCx llvm 16).atomicChild 0 (.inst 0) |>.toOption.isNone)
    "an atomic op through a bool lane pointer is accepted"
  -- aarch64-linux has the probe too (`Target.lanePtrProbe`: the T04 files' `load`/`pad` rows).
  let arm ← layoutsOf "stage2_llvm" 12 "aarch64-linux.6.8...6.8-gnu.2.39"
  require ([12, 16].all fun i => tyOk arm i && arm[i]!.laneBitPtr)
    "an aarch64-linux integer or bool lane pointer is rejected"
  IO.println "lane pointers: integer, float and bool lanes are bit-pointers on LLVM x86_64/aarch64"
  -- Every supported Zig version has the native evidence (`ZigVersion.lanePtrEvidence`), 0.17.1
  -- too: one layout for every version.
  for version in ZigVersion.all do
    let of ← layoutsOf "stage2_llvm" 12 "x86_64-linux.5.10...6.19-musl" version
    require ([12, 16, 17].all fun i => tyOk of i && of[i]! == llvm[i]!)
      s!"{version}: a bit-packed lane pointer is not the bit-pointer of 0.16.0"
    -- A lane of whole power-of-two bytes (Zig 0.17.1 types `&v[1]` of a `u32` vector so; up to
    -- 0.16.0 it is a plain `*u32`): the same bit-pointer, the vector's address, lane 1 at bit 32.
    let u32l := of[19]!
    require (tyOk of 19 && u32l.laneBitPtr && u32l.hostSize == 16 && u32l.bitOffset == 32)
      s!"{version}: lane 1 of u32x4 is not the bit-pointer at bit 32 of 16 host bytes"
    let lane (cx : CheckCtx) (ty : TyId) (k : Int) := (cx.lanePtr 0 ty (.inst 0) (.int 3 k)).toOption.isSome
    require (lane (laneCx of 5) 19 1 && !lane (laneCx of 5) 19 2 && !lane (laneCx of 2) 19 1)
      s!"{version}: a u32 lane pointer is not checked against its vector and lane"
  IO.println "lane pointers: one model for every Zig version and every lane width"
  -- The self-hosted x86_64 backend (`Dialect.laneStridePtrs`): an integer or float
  -- lane pointer is the vector's address with the lane's cell at `i * @sizeOf(T)`
  -- (`Layout.laneStridePtr`, no host), a `bool` lane pointer the bit-pointer (`x86BoolEnc`).
  for version in ZigVersion.all do
    let x86 ← layoutsOf "stage2_x86_64" (layouts := x86Exported) (version := version)
    require ([12, 17, 19].all fun i => tyOk x86 i && x86[i]!.laneStridePtr && !x86[i]!.laneBitPtr &&
        x86[i]!.hostSize == 0 && x86[i]!.bitOffset == 0)
      s!"{version}: a stage2_x86_64 integer or float lane pointer is not a lane cell"
    require (x86[12]!.vectorIndex == some 2 && x86[17]!.vectorIndex == some 1)
      s!"{version}: a stage2_x86_64 lane pointer lost its lane"
    let b5 := x86[16]!
    require (tyOk x86 16 && b5.laneBitPtr && !b5.laneStridePtr && b5.hostSize == 1 && b5.bitOffset == 3)
      s!"{version}: stage2_x86_64 bool5 lane 3 is not the bit-pointer at bit 3 of 1 host byte"
    require (!tyOk x86 18 && !x86[18]!.laneStridePtr)
      s!"{version}: a stage2_x86_64 runtime lane pointer is accepted"
    let lane (cx : CheckCtx) (ty : TyId) (k : Int) := (cx.lanePtr 0 ty (.inst 0) (.int 3 k)).toOption.isSome
    require (lane (laneCx x86 2) 12 2 && lane (laneCx x86 5) 19 1 && lane (laneCx x86 15) 16 3)
      s!"{version}: stage2_x86_64 &v[i] of its own lane rejected"
    require (!lane (laneCx x86 2) 12 1 && !lane (laneCx x86 5) 12 2 && !lane (laneCx x86 2) 19 1)
      s!"{version}: a stage2_x86_64 lane pointer of another lane or vector accepted"
    require ([12, 16].all fun i => ((laneCx x86 i).atomicChild 0 (.inst 0)).toOption.isNone)
      s!"{version}: an atomic op through a stage2_x86_64 lane pointer accepted"
    -- A device access (`--device-contract`) through the u32 lane pointer would read the
    -- vector's address, not the lane's cell.
    require (((laneCx x86 19).checkDeviceAccess 0 (.inst 0) 19 none).toOption.isNone)
      s!"{version}: a device access through a stage2_x86_64 lane pointer accepted"
  -- At an AVX CPU only the alignment changes (`stridedVectorLanes`): a lane's cell stays at
  -- `i * @sizeOf(T)`, so its lane pointers are the same lane cells and bit-pointers.
  for features in [#["sse2", "avx"], #["sse2", "avx", "avx2", "avx512f"]] do
    let avx ← layoutsOf "stage2_x86_64" (layouts := x86Exported) (features := features)
    require ([12, 17, 19].all fun i => tyOk avx i && avx[i]!.laneStridePtr && !avx[i]!.laneBitPtr)
      s!"stage2_x86_64 {features}: an integer or float lane pointer is not a lane cell"
    require (tyOk avx 16 && avx[16]!.laneBitPtr && !avx[16]!.laneStridePtr)
      s!"stage2_x86_64 {features}: a bool lane pointer is not the bit-pointer"
  IO.println "lane pointers: stage2_x86_64 lane cells at the element stride, bool lanes bit-pointers"
  for (backend, schema, triple) in [
      ("stage2_c", 12, "x86_64-linux.5.10...6.19-musl"), ("unverified", 11, "unverified"),
      ("stage2_llvm", 12, "riscv64-linux.5.10...6.19-musl"),
      ("stage2_llvm", 12, "arm-linux.5.10...6.19-musleabihf"),
      ("stage2_x86_64", 12, "x86_64-macos.13.0...15.0-none")] do
    let other ← layoutsOf backend schema triple
    require ([12, 16, 17, 19].all fun i => !tyOk other i && !other[i]!.laneBitPtr &&
        !other[i]!.laneStridePtr)
      s!"{backend} {triple}: a lane pointer is accepted"
  IO.println "lane pointers: other backends and targets rejected"
