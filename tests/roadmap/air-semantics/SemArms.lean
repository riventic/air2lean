import Air2Lean.SemAsmIsa
import Air2Lean.SemTree
import Air2Lean.SemUndefPtr
import ZigLean.Conc.Progress
import ZigLean.Conc.Sched

/-!
The interpreter's arms on concrete inputs (V01; the killing check of the `sem` mutants of
`mutations.py`, Q02).

Each check runs `Sem.execFunc` (one check `execBody` with a view) on a hand-built function of one
instruction kind and compares the outcome — a value, a panic or illegal-behaviour kind, or stuck —
with a literal that states Zig's meaning of that instruction on that input. The literals are
written out, never computed through `ZigLean`, so a check does not follow a changed arm. The
families: integer arithmetic in each overflow mode, division and remainder, bit and boolean
operations, comparisons of integers, booleans and pointers, casts, optionals and error unions,
constants, memory (blocks, register locals, read-only copies, fields, items of pointers and slices), control flow
and calls (the oracle, the panic handlers, the argument check, the frame's end), globals (the
memory at program start of a one-function program, `withGlobals`), and names, slices with a sentinel
and casts of errors, atomic operations (`atomicChecks`: a run of a concurrent body
with a fixed answer at each choice, on one and on two threads), and the calls bound to the thread model
(`boundChecks`: whole programs under the scheduler, over every schedule), and inline assembly (`asmChecks`: blocks
of both architectures under the functions of the instruction model).

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when
any check failed. `mutations.py` requires each designated mutant of `Air2Lean/Sem.lean` to fail
the checks it names, and `test_lean.py` each of `Air2Lean/SemTree.lean`.
-/

namespace SemArms

open Air2Lean Air2Lean.Sem

/-- How a run ends. -/
inductive Outcome where
  | val (v : Value)
  | err (e : Zig.Error)
  | stuck
  deriving DecidableEq

structure Check where
  name : String
  run : Zig.MemM Value
  want : Outcome

def outcome (x : Zig.MemM Value) : Outcome :=
  match (x.run {}).run with
  | some (.ok (v, _)) => .val v
  | some (.error e) => .err e
  | none => .stuck

/-! ## The type table of every function here -/

def tU8 : TyId := 0
def tI8 : TyId := 1
def tBool : TyId := 2
def tVoid : TyId := 3
def tNoret : TyId := 4
def tU32 : TyId := 5
def tPU8 : TyId := 6
def tOpt : TyId := 7
def tSet : TyId := 8
def tEU : TyId := 9
def tU64 : TyId := 10
def tS : TyId := 11
def tPS : TyId := 12
def tMany : TyId := 13
def tSlice : TyId := 14
def tArr : TyId := 15
def tPArr : TyId := 16
def tPBool : TyId := 17
def tPPU8 : TyId := 18
def tPU32 : TyId := 19
def tManyU32 : TyId := 20
def tArr2 : TyId := 21
def tPArr2 : TyId := 22
def tArrZ : TyId := 23
def tPArrZ : TyId := 24
def tU7 : TyId := 25
def tPU7 : TyId := 26
def tI7 : TyId := 27
def tPI7 : TyId := 28
def tP : TyId := 29
def tPP : TyId := 30
def tN : TyId := 31
def tPN : TyId := 32
def tArrP : TyId := 33
def tPArrP : TyId := 34
def tTup : TyId := 35
def tPOpt : TyId := 36
def tK : TyId := 37
def tPSlice : TyId := 38
def tS7 : TyId := 39
def tPS7 : TyId := 40
def tArrN : TyId := 41
def tPTup : TyId := 42
def tE : TyId := 43
def tPE : TyId := 44
def tL : TyId := 45
def tPr : TyId := 46
def tC : TyId := 47
def tPL : TyId := 48
def tOptL : TyId := 49
def tPOptL : TyId := 50
def tPPr : TyId := 51
def tC7 : TyId := 52
def tPC7 : TyId := 53
def tArrL : TyId := 54
def tPU64 : TyId := 62
def tPMany : TyId := 63
def tArrZv : TyId := 64
def tOptP : TyId := 65
def tPOptP : TyId := 66
def tOptSl : TyId := 67
def tPOptSl : TyId := 68
def tOptP32 : TyId := 69

/-- The aggregate types: `P { x: u8, y: u32 }` laid out with `y` first (offsets 4 and 0, three
padding bytes at the end), `N { p: P, on: bool }`, `[2]P`, the tuple `{ u8, bool }`, a `packed`
struct `K`, `S7 { v: u7 }` (an integer with a padding bit), and the empty struct `E`. -/
def aggTypes : Array Ty := #[
  .struct "P" "auto" #[("x", tU8), ("y", tU32)], .ptr "one" false tP,
  .struct "N" "auto" #[("p", tP), ("on", tBool)], .ptr "one" false tN,
  .array 2 tP false, .ptr "one" false tArrP, .tuple #[tU8, tBool], .ptr "one" false tOpt,
  .struct "K" "packed" #[("a", tU8)], .ptr "one" false tSlice,
  .struct "S7" "auto" #[("v", tU7)], .ptr "one" false tS7, .array 1 tN false,
  .ptr "one" false tTup, .struct "E" "auto" #[], .ptr "one" false tE]

def baseTypes : Array Ty := #[
  .int false 8, .int true 8, .bool, .void, .noreturn, .int false 32,
  .ptr "one" false tU8, .optional tU8, .errorSet (some #["A", "B"]), .errorUnion tSet tU8,
  .int false 64, .struct "S" "extern" #[("a", tU8), ("b", tU8), ("c", tU32)],
  .ptr "one" false tS, .ptr "many" false tU8, .ptr "slice" false tU8, .array 4 tU8 false,
  .ptr "one" false tArr, .ptr "one" false tBool, .ptr "one" false tPU8, .ptr "one" false tU32,
  .ptr "many" false tU32, .array 2 tU8 false, .ptr "one" false tArr2, .array 2 tU8 true,
  .ptr "one" false tArrZ, .int false 7, .ptr "one" false tU7, .int true 7, .ptr "one" false tI7]

/-- The enum types: the exhaustive `L = enum(u8) { red, yellow, green }`, the exhaustive
`Pr = enum(i8) { low = -1, mid = 0, high = 5 }` (a signed tag, values out of order), the
non-exhaustive `C = enum(u8) { ok, warn, _ }`, `?L`, and the non-exhaustive `C7 = enum(i7) { m = -1, _ }`
(a tag with a padding bit). -/
def enumTypes : Array Ty := #[
  .enum "L" tU8 true #[("red", 0), ("yellow", 1), ("green", 2)],
  .enum "Pr" tI8 true #[("low", -1), ("mid", 0), ("high", 5)],
  .enum "C" tU8 false #[("ok", 0), ("warn", 1)], .ptr "one" false tL, .optional tL,
  .ptr "one" false tOptL, .ptr "one" false tPr, .enum "C7" tI7 false #[("m", -1)],
  .ptr "one" false tC7, .array 2 tL false]

def tF16 : TyId := 55
def tF32 : TyId := 56
def tF64 : TyId := 57
def tF80 : TyId := 58
def tF128 : TyId := 59
def tPF64 : TyId := 60
def tOptF32 : TyId := 61

/-- The float types, `*f64` and `?f32`. -/
def floatTypes : Array Ty := #[
  .float 16, .float 32, .float 64, .float 80, .float 128, .ptr "one" false tF64, .optional tF32]

/-- The pointers into a slice's fields (`*u64`, `*[*]u8`) and `[2:5]u8`, an array whose sentinel
has its exported value (`sentinel_value`). -/
def bulkTypes : Array Ty := #[.ptr "one" false tU64, .ptr "one" false tMany, .array 2 tU8 true]

/-- The optional pointers and slices `?*u8`, `*?*u8`, `?[]u8`, `*?[]u8` and `?*u32`. -/
def optTypes : Array Ty := #[.optional tPU8, .ptr "one" false tOptP, .optional tSlice,
  .ptr "one" false tOptSl, .optional tPU32]

def tV4U8 : TyId := 70
def tPV4U8 : TyId := 71
def tV4B : TyId := 72
def tPV4B : TyId := 73
def tV4I8 : TyId := 74
def tV4U32 : TyId := 75
def tV2U8 : TyId := 76
def tV4U7 : TyId := 77
def tPV4U7 : TyId := 78
def tV3U8s : TyId := 79
def tPV3U8s : TyId := 80
def tV4U7x : TyId := 81
def tPV4U7x : TyId := 82
def tV2F32 : TyId := 83
def tV4L : TyId := 84

/-- The vector types: `@Vector(4, u8)`, `@Vector(4, bool)`, `@Vector(4, i8)`, `@Vector(4, u32)`,
`@Vector(2, u8)`, `@Vector(4, u7)` with the LLVM backend's bit-packed lanes, `@Vector(3, u8)`
with the self-hosted x86_64 backend's strided lanes (16 bytes at the baseline CPU),
`@Vector(4, u7)` of a layout without packed or strided lanes, `@Vector(2, f32)` (float lanes: no
vector here), and a vector of the enum `L` (no lane kind of a Zig vector: none here). -/
def vecTypes : Array Ty := #[
  .vector 4 tU8, .ptr "one" false tV4U8, .vector 4 tBool, .ptr "one" false tV4B, .vector 4 tI8,
  .vector 4 tU32, .vector 2 tU8, .vector 4 tU7, .ptr "one" false tV4U7, .vector 3 tU8,
  .ptr "one" false tV3U8s, .vector 4 tU7, .ptr "one" false tV4U7x, .vector 2 tF32, .vector 4 tL]

def tPEU : TyId := 85
def tPSet : TyId := 86
def tOptE : TyId := 87
def tPOptE : TyId := 88
def tAny : TyId := 89
def tAnyU : TyId := 90
def tPAnyU : TyId := 91
def tEUV : TyId := 92
def tPEUV : TyId := 93
def tEU32 : TyId := 94
def tPEU32 : TyId := 95
def tBox : TyId := 96
def tPBox : TyId := 97
def tEUBad : TyId := 98
def tPEUBad : TyId := 99
def tPOptEE : TyId := 100
def tPAny : TyId := 101

/-- The error types in memory, `E = error{A, B}`: `*E!u8` (the code first), `*E`, `?E`, `anyerror`,
`anyerror!u8`, `E!void`, `E!u32` (the payload first), the struct `Box { e: E, u: E!u8 }`, and an
`E!i8` whose layout in the export is not the model's. -/
def errTypes : Array Ty := #[
  .ptr "one" false tEU, .ptr "one" false tSet, .optional tSet, .ptr "one" false tOptE,
  .errorSet none, .errorUnion tAny tU8, .ptr "one" false tAnyU, .errorUnion tSet tVoid,
  .ptr "one" false tEUV, .errorUnion tSet tU32, .ptr "one" false tEU32,
  .struct "Box" "auto" #[("e", tSet), ("u", tEU)], .ptr "one" false tBox, .errorUnion tSet tI8,
  .ptr "one" false tEUBad, .ptr "one" false tPSet, .ptr "one" false tAny]

def tU0 : TyId := 102
def tPU0 : TyId := 103
def tPVoid : TyId := 104
def tArrU0 : TyId := 105
def tPArrU0 : TyId := 106
def tOne : TyId := 107
def tPOne : TyId := 108
def tNone : TyId := 109
def tPNone : TyId := 110
def tTupZ : TyId := 111
def tPTupZ : TyId := 112

/-- The types without bits: `u0`, `[2]u0`, `One = enum(u0) { only }`, `None = enum(u0) {}` (no value)
and the tuple `{ void, u0 }`, with their pointers and `*void`. -/
def unitTypes : Array Ty := #[
  .int false 0, .ptr "one" false tU0, .ptr "one" false tVoid, .array 2 tU0 false,
  .ptr "one" false tArrU0, .enum "One" tU0 true #[("only", 0)], .ptr "one" false tOne,
  .enum "None" tU0 true #[], .ptr "one" false tNone, .tuple #[tVoid, tU0], .ptr "one" false tTupZ]

def tName : TyId := 113
def tSetABC : TyId := 114
def tSet2 : TyId := 115
def tEU2 : TyId := 116
def tEUABC : TyId := 117
def tU16 : TyId := 118
def tOptName : TyId := 119

/-- The type of a name `[:0]const u8`, the error sets `error{A, B, C}` and a second id of
`E = error{A, B}`, their error unions with `u8`, the error code `u16`, and `?[:0]const u8`. -/
def nameTypes : Array Ty := #[
  .ptr "slice" true tU8, .errorSet (some #["A", "B", "C"]), .errorSet (some #["A", "B"]),
  .errorUnion tSet2 tU8, .errorUnion tSetABC tU8, .int false 16, .optional tName]

def tPU16 : TyId := 120
def tU12 : TyId := 121
def tPU12 : TyId := 122

/-- Integers of two bytes, for the byte order: `*u16`, `u12` and `*u12`. -/
def orderTypes : Array Ty := #[.ptr "one" false tU16, .int false 12, .ptr "one" false tU12]

def tCP : TyId := 123
def tPCP : TyId := 124
def tOptCP : TyId := 125
def tCP32 : TyId := 126
def tAz : TyId := 127
def tAzS : TyId := 128
def tAzArr : TyId := 129
def tAzSl : TyId := 130
def tAzOpt : TyId := 131
def tPAzSl : TyId := 132

/-- The pointers with address zero as a value: `[*c]u8`, `*[*c]u8`, `?[*c]u8` (a flag after the
pointer), `[*c]u32`, `*allowzero u8`, `*allowzero S`, `*allowzero [4]u8`, `[]allowzero u8`,
`*allowzero ?u8` and `*[]allowzero u8`. -/
def nullTypes : Array Ty := #[
  .ptr "c" false tU8, .ptr "one" false tCP, .optional tCP, .ptr "c" false tU32, .ptr "one" false tU8,
  .ptr "one" false tS, .ptr "one" false tArr, .ptr "slice" false tU8, .ptr "one" false tOpt,
  .ptr "one" false tAzSl]

def tU1 : TyId := 133
def tU3 : TyId := 134
def tU4 : TyId := 135
def tOvU8 : TyId := 136
def tOvI8 : TyId := 137
def tOvU7 : TyId := 138
def tV4U1 : TyId := 139
def tV4U3 : TyId := 140
def tV4U4 : TyId := 141
def tOvV4U8 : TyId := 142
def tOvV4I8 : TyId := 143
def tOvMixed : TyId := 144
def tOvLen : TyId := 145
def tPairU8 : TyId := 146

/-- The types of the bit operations: the shift counts `u3`, the bit counts `u4`, the results of the overflow
builtins (`{ u8, u1 }`, `{ i8, u1 }`, `{ u7, u1 }`, `{ @Vector(4, u8), @Vector(4, u1) }` and its `i8` twin),
and three pairs that are no such result (a vector with one flag; vectors of two lengths; `{ u8, u8 }`). -/
def bitTypes : Array Ty := #[
  .int false 1, .int false 3, .int false 4, .tuple #[tU8, tU1], .tuple #[tI8, tU1], .tuple #[tU7, tU1],
  .vector 4 tU1, .vector 4 tU3, .vector 4 tU4, .tuple #[tV4U8, tV4U1], .tuple #[tV4I8, tV4U1],
  .tuple #[tV4U8, tU1], .tuple #[tV2U8, tV4U1], .tuple #[tU8, tU8]]

def tV3F32 : TyId := 147
def tV2F64 : TyId := 148
def tV2F80 : TyId := 149
def tV2F128 : TyId := 150
def tV2B : TyId := 151
def tV2I8 : TyId := 152
def tArrF32 : TyId := 153
def tV2P : TyId := 154

/-- Vectors of float lanes, the vectors that they are compared and converted to, `[2]f32`, and a vector of
pointers (no lane kind of the subset). -/
def floatVecTypes : Array Ty := #[
  .vector 3 tF32, .vector 2 tF64, .vector 2 tF80, .vector 2 tF128, .vector 2 tBool, .vector 2 tI8,
  .array 2 tF32 false, .vector 2 tPU8]

def types : Array Ty :=
  baseTypes ++ aggTypes ++ enumTypes ++ floatTypes ++ bulkTypes ++ optTypes ++ vecTypes ++
    errTypes ++ unitTypes ++ nameTypes ++ orderTypes ++ nullTypes ++ bitTypes ++ floatVecTypes

def ptrLayout (align : Nat) : Layout := { size := some 8, align := some 8, ptrAlign := some align }

def aggLayouts : Array Layout := #[
  { size := some 8, align := some 4, offsets := #[4, 0] }, ptrLayout 4,
  { size := some 12, align := some 4, offsets := #[0, 8] }, ptrLayout 4,
  { size := some 16, align := some 4 }, ptrLayout 4,
  { size := some 2, align := some 1, offsets := #[0, 1] }, ptrLayout 1,
  { size := some 1, align := some 1 }, ptrLayout 8,
  { size := some 1, align := some 1, offsets := #[0] }, ptrLayout 1,
  { size := some 12, align := some 4 }, ptrLayout 1,
  { size := some 0, align := some 1, offsets := #[] }, ptrLayout 1]

def baseLayouts : Array Layout := #[
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, { size := some 0, align := some 1 }, {},
  { size := some 4, align := some 4 }, ptrLayout 1, { size := some 2, align := some 1 },
  { size := some 2, align := some 2 }, { size := some 4, align := some 2 },
  { size := some 8, align := some 8 }, { size := some 8, align := some 4, offsets := #[0, 1, 4] },
  ptrLayout 4, ptrLayout 1, { size := some 16, align := some 8, ptrAlign := some 1 },
  { size := some 4, align := some 1 }, ptrLayout 1, ptrLayout 1, ptrLayout 8, ptrLayout 4,
  ptrLayout 4, { size := some 2, align := some 1 }, ptrLayout 1, { size := some 3, align := some 1 },
  ptrLayout 1, { size := some 1, align := some 1 }, ptrLayout 1, { size := some 1, align := some 1 },
  ptrLayout 1]

def enumLayouts : Array Layout := #[
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, ptrLayout 1, { size := some 2, align := some 1 }, ptrLayout 1,
  ptrLayout 1, { size := some 1, align := some 1 }, ptrLayout 1, { size := some 2, align := some 1 }]

def floatLayouts : Array Layout := #[
  { size := some 2, align := some 2 }, { size := some 4, align := some 4 },
  { size := some 8, align := some 8 }, { size := some 16, align := some 16 },
  { size := some 16, align := some 16 }, ptrLayout 8, { size := some 8, align := some 4 }]

def bulkLayouts : Array Layout := #[ptrLayout 8, ptrLayout 8,
  { size := some 3, align := some 1, sentinel := true, sentinelValue := some (.int 5) }]

def optLayouts : Array Layout := #[{ size := some 8, align := some 8 }, ptrLayout 8,
  { size := some 16, align := some 8 }, ptrLayout 8, { size := some 8, align := some 8 }]

def vecLayouts : Array Layout := #[
  { size := some 4, align := some 4 }, ptrLayout 1, { size := some 1, align := some 1 }, ptrLayout 1,
  { size := some 4, align := some 4 }, { size := some 16, align := some 16 },
  { size := some 2, align := some 2 }, { size := some 4, align := some 4, packedLanes := true },
  ptrLayout 1, { size := some 16, align := some 16, stridedLanes := true }, ptrLayout 16,
  { size := some 4, align := some 4 }, ptrLayout 1, { size := some 8, align := some 8 },
  { size := some 4, align := some 4 }]

def errLayouts : Array Layout := #[
  ptrLayout 2, ptrLayout 2, { size := some 2, align := some 2 }, ptrLayout 2,
  { size := some 2, align := some 2 }, { size := some 4, align := some 2 }, ptrLayout 2,
  { size := some 2, align := some 2 }, ptrLayout 2, { size := some 8, align := some 4 }, ptrLayout 4,
  { size := some 6, align := some 2, offsets := #[0, 2] }, ptrLayout 2,
  { size := some 6, align := some 2 }, ptrLayout 2, ptrLayout 8, ptrLayout 2]

def unitLayout : Layout := { size := some 0, align := some 1 }

def unitLayouts : Array Layout := #[
  unitLayout, ptrLayout 1, ptrLayout 1, unitLayout, ptrLayout 1, unitLayout, ptrLayout 1,
  unitLayout, ptrLayout 1, { unitLayout with offsets := #[0, 0] }, ptrLayout 1]

def nameLayouts : Array Layout := #[
  { size := some 16, align := some 8, ptrAlign := some 1, sentinel := true },
  { size := some 2, align := some 2 }, { size := some 2, align := some 2 },
  { size := some 4, align := some 2 }, { size := some 4, align := some 2 },
  { size := some 2, align := some 2 }, { size := some 16, align := some 8 }]

def orderLayouts : Array Layout := #[ptrLayout 2, { size := some 2, align := some 2 }, ptrLayout 2]

def nullLayout (align : Nat) : Layout := { ptrLayout align with allowzero := true }

def nullLayouts : Array Layout := #[
  nullLayout 1, ptrLayout 8, { size := some 16, align := some 8 }, nullLayout 4, nullLayout 1,
  nullLayout 4, nullLayout 1, { nullLayout 1 with size := some 16 }, nullLayout 1, ptrLayout 8]

def bitLayouts : Array Layout :=
  let byte : Layout := { size := some 1, align := some 1 }
  let two : Layout := { size := some 2, align := some 1, offsets := #[0, 1] }
  let vec : Layout := { size := some 4, align := some 4 }
  let vecs : Layout := { size := some 8, align := some 4, offsets := #[0, 4] }
  #[byte, byte, byte, two, two, two, vec, vec, vec, vecs, vecs, vecs, vecs, two]

def layouts : Array Layout :=
  baseLayouts ++ aggLayouts ++ enumLayouts ++ floatLayouts ++ bulkLayouts ++ optLayouts ++ vecLayouts ++
    errLayouts ++ unitLayouts ++ nameLayouts ++ orderLayouts ++ nullLayouts ++ bitLayouts ++
    -- The types of `floatVecTypes` have no layout: they are values only.
    Array.replicate floatVecTypes.size ({} : Layout)

/-- A function `arms.f` with the given parameter types: its `arg` instructions `0, 1, …`, then
`body`. -/
def fn (params : Array TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_17_1, name := "arms.f", params, ret := tU8, types, layouts,
    globals := #[],
    body := (params.mapIdx fun k t => (⟨k, t, .arg k⟩ : Inst)) ++ body }

def ret (id : InstId) (v : Val) : Inst := ⟨id, tNoret, .ret v⟩

/-- `f(a, b) = op a b` at the result type `rt`. -/
def bin (pt rt : TyId) (op : Val → Val → Op) : Func :=
  fn #[pt, pt] #[⟨2, rt, op (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]

/-- `f(a) = op a` at the result type `rt`. -/
def un (pt rt : TyId) (op : Val → Op) : Func :=
  fn #[pt] #[⟨1, rt, op (.inst 0)⟩, ret 2 (.inst 1)]

def u8 (n : Nat) : Value := .int false 8 (BitVec.ofNat 8 n)
def i8 (n : Int) : Value := .int true 8 (BitVec.ofInt 8 n)
def u32 (n : Nat) : Value := .int false 32 (BitVec.ofNat 32 n)
def u64 (n : Nat) : Value := .int false 64 (BitVec.ofNat 64 n)
def cU8 (n : Int) : Val := .int tU8 n
def cIdx (n : Int) : Val := .int tU64 n

/-- The one direct callee: `arms.pair(a, b) = 16 a + b`, so the order of the arguments shows. -/
def oracle : Oracle := fun name vs =>
  match name, vs with
  | "arms.pair", [a, b] => pure (.int false 8 (a.toBV 8 * 16 + b.toBV 8))
  | _, _ => StateT.lift Sem.stuck

def exec (f : Func) (args : List Value) (prog : Prog := { funcs := #[] }) : Zig.MemM Value :=
  execFunc prog oracle f args

def good (name : String) (f : Func) (args : List Value) (v : Value) : Check :=
  ⟨name, exec f args, .val v⟩

def bad (name : String) (f : Func) (args : List Value) (e : Zig.Error) : Check :=
  ⟨name, exec f args, .err e⟩

def stuckOn (name : String) (f : Func) (args : List Value) : Check :=
  ⟨name, exec f args, .stuck⟩

/-! ## Arithmetic -/

def arith (op : ArithOp) (mode : Mode) (t : TyId := tU8) : Func := bin t t (.arith op mode)

def arithChecks : List Check := [
  good "arith.add.checked" (arith .add .checked) [u8 3, u8 4] (u8 7),
  bad "arith.add.checked.overflow" (arith .add .checked) [u8 200, u8 100] .overflow,
  good "arith.add.unchecked" (arith .add .unchecked) [u8 3, u8 4] (u8 7),
  bad "arith.add.unchecked.overflow" (arith .add .unchecked) [u8 200, u8 100] .illegal,
  good "arith.add.wrap" (arith .add .wrap) [u8 200, u8 100] (u8 44),
  good "arith.add.sat" (arith .add .sat) [u8 200, u8 100] (u8 255),
  good "arith.sub.checked" (arith .sub .checked) [u8 5, u8 3] (u8 2),
  bad "arith.sub.checked.overflow" (arith .sub .checked) [u8 3, u8 5] .overflow,
  good "arith.sub.unchecked" (arith .sub .unchecked) [u8 5, u8 3] (u8 2),
  bad "arith.sub.unchecked.overflow" (arith .sub .unchecked) [u8 3, u8 5] .illegal,
  good "arith.sub.wrap" (arith .sub .wrap) [u8 3, u8 5] (u8 254),
  good "arith.sub.sat" (arith .sub .sat) [u8 3, u8 5] (u8 0),
  good "arith.mul.checked" (arith .mul .checked) [u8 3, u8 5] (u8 15),
  bad "arith.mul.checked.overflow" (arith .mul .checked) [u8 20, u8 20] .overflow,
  good "arith.mul.unchecked" (arith .mul .unchecked) [u8 3, u8 5] (u8 15),
  bad "arith.mul.unchecked.overflow" (arith .mul .unchecked) [u8 20, u8 20] .illegal,
  good "arith.mul.wrap" (arith .mul .wrap) [u8 20, u8 20] (u8 144),
  good "arith.mul.sat" (arith .mul .sat) [u8 20, u8 20] (u8 255),
  -- The signedness is the type's: `100 + 100` overflows `i8` and `-1 + 1` does not.
  bad "arith.add.signed.overflow" (arith .add .checked tI8) [i8 100, i8 100] .overflow,
  good "arith.add.signed" (arith .add .checked tI8) [i8 (-1), i8 1] (i8 0),
  good "arith.add.signed.sat" (arith .add .sat tI8) [i8 100, i8 100] (i8 127),
  good "arith.sub.signed.sat" (arith .sub .sat tI8) [i8 (-100), i8 100] (i8 (-128)),
  -- An operand of another width than the instruction's type is ill-typed.
  stuckOn "arith.width" (fn #[tU32, tU32] #[⟨2, tU8, .arith .add .checked (.inst 0) (.inst 1)⟩,
    ret 3 (.inst 2)]) [u32 1, u32 2]]

def div (op : DivOp) (t : TyId := tI8) : Func := bin t t (.div op)

-- Sema checks the divisor, `minInt / -1` and an exact division's remainder in instructions
-- before the operation (the panic handlers of `callChecks`), so one that reaches it is illegal.
def divChecks : List Check := [
  good "div.trunc" (div .divTrunc) [i8 7, i8 2] (i8 3),
  good "div.trunc.neg" (div .divTrunc) [i8 (-7), i8 2] (i8 (-3)),
  bad "div.trunc.zero" (div .divTrunc) [i8 7, i8 0] .illegal,
  bad "div.trunc.overflow" (div .divTrunc) [i8 (-128), i8 (-1)] .illegal,
  good "div.trunc.unsigned" (div .divTrunc tU8) [u8 200, u8 3] (u8 66),
  good "div.floor" (div .divFloor) [i8 7, i8 2] (i8 3),
  good "div.floor.neg" (div .divFloor) [i8 (-7), i8 2] (i8 (-4)),
  good "div.exact" (div .divExact) [i8 6, i8 2] (i8 3),
  bad "div.exact.remainder" (div .divExact) [i8 7, i8 2] .illegal,
  good "div.rem" (div .rem) [i8 7, i8 2] (i8 1),
  good "div.rem.neg" (div .rem) [i8 (-7), i8 2] (i8 (-1)),
  bad "div.rem.zero" (div .rem) [i8 7, i8 0] .illegal,
  good "div.mod" (div .mod) [i8 7, i8 2] (i8 1),
  good "div.mod.neg" (div .mod) [i8 (-7), i8 2] (i8 1),
  good "div.ceil" (div .divCeil) [i8 7, i8 2] (i8 4),
  good "div.ceil.neg" (div .divCeil) [i8 (-7), i8 2] (i8 (-3)),
  good "minmax.max" (bin tU8 tU8 (.minMax true)) [u8 3, u8 5] (u8 5),
  good "minmax.min" (bin tU8 tU8 (.minMax false)) [u8 3, u8 5] (u8 3),
  good "minmax.max.signed" (bin tI8 tI8 (.minMax true)) [i8 (-1), i8 1] (i8 1),
  good "minmax.min.signed" (bin tI8 tI8 (.minMax false)) [i8 (-1), i8 1] (i8 (-1))]

def bitChecks : List Check := [
  good "bit.and" (bin tU8 tU8 (.bit .and)) [u8 12, u8 10] (u8 8),
  good "bit.or" (bin tU8 tU8 (.bit .or)) [u8 12, u8 10] (u8 14),
  good "bit.xor" (bin tU8 tU8 (.bit .xor)) [u8 12, u8 10] (u8 6),
  good "bit.and.bool" (bin tBool tBool (.bit .and)) [.bool true, .bool false] (.bool false),
  good "bit.and.bool.true" (bin tBool tBool (.bit .and)) [.bool true, .bool true] (.bool true),
  good "bit.or.bool" (bin tBool tBool (.bit .or)) [.bool true, .bool false] (.bool true),
  good "bit.or.bool.false" (bin tBool tBool (.bit .or)) [.bool false, .bool false] (.bool false),
  good "bit.xor.bool" (bin tBool tBool (.bit .xor)) [.bool true, .bool true] (.bool false),
  good "bit.xor.bool.true" (bin tBool tBool (.bit .xor)) [.bool true, .bool false] (.bool true),
  good "not.int" (un tU8 tU8 .not) [u8 15] (u8 240),
  good "not.bool" (un tBool tBool .not) [.bool true] (.bool false),
  good "bool.and" (bin tBool tBool .boolAnd) [.bool true, .bool false] (.bool false),
  good "bool.and.true" (bin tBool tBool .boolAnd) [.bool true, .bool true] (.bool true),
  good "bool.or" (bin tBool tBool .boolOr) [.bool true, .bool false] (.bool true),
  good "bool.or.false" (bin tBool tBool .boolOr) [.bool false, .bool false] (.bool false)]

/-! ## Comparisons -/

/-- `op` on `(3, 5)`, `(5, 5)` and `(5, 3)`. -/
def cmpRow (label : String) (op : CmpOp) (lt eq gt : Bool) : List Check := [
  good s!"cmp.{label}.less" (bin tU8 tBool (.cmp op)) [u8 3, u8 5] (.bool lt),
  good s!"cmp.{label}.equal" (bin tU8 tBool (.cmp op)) [u8 5, u8 5] (.bool eq),
  good s!"cmp.{label}.greater" (bin tU8 tBool (.cmp op)) [u8 5, u8 3] (.bool gt)]

/-- Four bytes `10, 20, 30, 40` in a block of their own; `k` gets the pointer to the first. -/
def withBytes (k : Zig.Ptr → Zig.MemM Value) : Zig.MemM Value := do
  let p ← Zig.allocStack 4 1
  Zig.store 1 p (10 : BitVec 8)
  Zig.store 1 (p.elem 1 1) (20 : BitVec 8)
  Zig.store 1 (p.elem 1 2) (30 : BitVec 8)
  Zig.store 1 (p.elem 1 3) (40 : BitVec 8)
  k p

/-- `op` on the pointers to items `a` and `b` of one block. -/
def ptrCmp (label : String) (op : CmpOp) (a b : Nat) (want : Bool) : Check :=
  ⟨s!"cmp.ptr.{label}", withBytes fun p =>
    exec (bin tMany tBool (.cmp op)) [.ptr (p.elem 1 (BitVec.ofNat 64 a)), .ptr (p.elem 1 (BitVec.ofNat 64 b))],
    .val (.bool want)⟩

/-- `%0 < %1` in an environment that binds `%0` and `%1` at the type `t` to `a` and `b`. -/
def cmpIn (t : TyId) (a b : Value) : Zig.MemM Value :=
  StateT.lift (evalPure (bin t tBool (.cmp .lt))
    (Env.set (Env.set (fun _ => none) 0 t a) 1 t b) ⟨2, tBool, .cmp .lt (.inst 0) (.inst 1)⟩)

def cmpChecks : List Check :=
  cmpRow "lt" .lt true false false ++ cmpRow "le" .le true true false ++
  cmpRow "gt" .gt false false true ++ cmpRow "ge" .ge false true true ++
  cmpRow "eq" .eq false true false ++ cmpRow "ne" .ne true false true ++ [
  good "cmp.lt.signed" (bin tI8 tBool (.cmp .lt)) [i8 (-1), i8 1] (.bool true),
  good "cmp.ge.signed" (bin tI8 tBool (.cmp .ge)) [i8 (-1), i8 1] (.bool false),
  -- The static type chooses the sign and width (`cmpTy?`), not the value: in an environment
  -- that binds a value of the other sign at the type, `0xff < 1` is unsigned at `u8`, signed at
  -- `i8`; at a type that is no integer, an integer value is stuck.
  ⟨"cmp.lt.sign-of-type.unsigned", cmpIn tU8 (i8 (-1)) (i8 1), .val (.bool false)⟩,
  ⟨"cmp.lt.sign-of-type.signed", cmpIn tI8 (u8 255) (u8 1), .val (.bool true)⟩,
  ⟨"cmp.lt.sign-of-type.no-integer", cmpIn tBool (u8 0) (u8 1), .stuck⟩,
  -- An enum compares at its tag type (`Pr` is `enum(i8)`); another width is stuck.
  ⟨"cmp.lt.sign-of-type.enum-tag", cmpIn tPr (u8 255) (u8 5), .val (.bool true)⟩,
  ⟨"cmp.lt.width-of-type", cmpIn tU32 (u8 1) (u8 2), .stuck⟩,
  good "cmp.bool.eq" (bin tBool tBool (.cmp .eq)) [.bool true, .bool true] (.bool true),
  good "cmp.bool.eq.differ" (bin tBool tBool (.cmp .eq)) [.bool true, .bool false] (.bool false),
  good "cmp.bool.ne" (bin tBool tBool (.cmp .ne)) [.bool true, .bool false] (.bool true),
  good "cmp.bool.ne.same" (bin tBool tBool (.cmp .ne)) [.bool true, .bool true] (.bool false),
  stuckOn "cmp.bool.lt" (bin tBool tBool (.cmp .lt)) [.bool false, .bool true],
  ptrCmp "eq.same" .eq 1 1 true, ptrCmp "eq.differ" .eq 1 2 false,
  ptrCmp "ne.same" .ne 1 1 false, ptrCmp "ne.differ" .ne 1 2 true,
  ptrCmp "lt.less" .lt 1 2 true, ptrCmp "lt.equal" .lt 1 1 false, ptrCmp "lt.greater" .lt 2 1 false,
  ptrCmp "le.less" .le 1 2 true, ptrCmp "le.equal" .le 1 1 true, ptrCmp "le.greater" .le 2 1 false,
  ptrCmp "gt.less" .gt 1 2 false, ptrCmp "gt.equal" .gt 1 1 false, ptrCmp "gt.greater" .gt 2 1 true,
  ptrCmp "ge.less" .ge 1 2 false, ptrCmp "ge.equal" .ge 1 1 true, ptrCmp "ge.greater" .ge 2 1 true]

/-! ## Casts, optionals, error unions, constants -/

def castChecks : List Check := [
  good "cast.int" (un tU32 tU8 (.intCast true)) [u32 200] (u8 200),
  bad "cast.int.overflow" (un tU32 tU8 (.intCast true)) [u32 300] .overflow,
  bad "cast.int.unsafe.overflow" (un tU32 tU8 (.intCast false)) [u32 300] .illegal,
  bad "cast.int.negative" (un tI8 tU8 (.intCast true)) [i8 (-1)] .overflow,
  bad "cast.int.to.signed" (un tU8 tI8 (.intCast true)) [u8 200] .overflow,
  bad "cast.int.negative.widen" (un tI8 tU32 (.intCast true)) [i8 (-1)] .overflow,
  good "cast.int.widen.signed" (un tI8 tU32 (.intCast true)) [i8 5] (u32 5),
  good "cast.trunc" (un tU32 tU8 .trunc) [u32 511] (u8 255),
  good "cast.trunc.signed" (un tU32 tI8 .trunc) [u32 384] (i8 (-128)),
  good "cast.bitcast" (un tU8 tI8 (.bitcast false)) [u8 200] (i8 (-56)),
  good "cast.bitcast.unsigned" (un tI8 tU8 (.bitcast false)) [i8 (-1)] (u8 255),
  stuckOn "cast.bitcast.width" (un tU32 tU8 (.bitcast false)) [u32 1]]

def optChecks : List Check := [
  good "opt.nonnull.some" (un tOpt tBool .isNonNull) [.optSome (u8 7)] (.bool true),
  good "opt.nonnull.none" (un tOpt tBool .isNonNull) [.optNone] (.bool false),
  good "opt.null.some" (un tOpt tBool .isNull) [.optSome (u8 7)] (.bool false),
  good "opt.null.none" (un tOpt tBool .isNull) [.optNone] (.bool true),
  good "opt.payload" (un tOpt tU8 .optPayload) [.optSome (u8 7)] (u8 7),
  bad "opt.payload.none" (un tOpt tU8 .optPayload) [.optNone] .illegal,
  good "opt.wrap" (un tU8 tOpt .wrapOptional) [u8 7] (.optSome (u8 7)),
  stuckOn "opt.wrap.type" (un tU8 tU8 .wrapOptional) [u8 7],
  good "err.iserr.ok" (un tEU tBool .isErr) [.errOk (u8 7)] (.bool false),
  good "err.iserr.err" (un tEU tBool .isErr) [.errErr "A"] (.bool true),
  good "err.isnonerr.ok" (un tEU tBool .isNonErr) [.errOk (u8 7)] (.bool true),
  good "err.isnonerr.err" (un tEU tBool .isNonErr) [.errErr "A"] (.bool false),
  good "err.payload" (un tEU tU8 .errPayload) [.errOk (u8 7)] (u8 7),
  bad "err.payload.err" (un tEU tU8 .errPayload) [.errErr "A"] .illegal,
  good "err.code" (un tEU tSet .errCode) [.errErr "A"] (.errName "A"),
  bad "err.code.ok" (un tEU tSet .errCode) [.errOk (u8 7)] .illegal,
  good "err.wrap.payload" (un tU8 tEU .wrapErrPayload) [u8 7] (.errOk (u8 7)),
  good "err.wrap.err" (un tSet tEU .wrapErr) [.errName "B"] (.errErr "B"),
  stuckOn "err.wrap.type" (un tU8 tU8 .wrapErrPayload) [u8 7]]

def constChecks : List Check := [
  good "const.int" (fn #[] #[ret 0 (cU8 200)]) [] (u8 200),
  good "const.int.negative" (fn #[] #[ret 0 (.int tI8 (-3))]) [] (i8 (-3)),
  good "const.bool" (fn #[] #[ret 0 (.bool true)]) [] (.bool true),
  good "const.void" (fn #[] #[ret 0 .void]) [] .void,
  good "const.opt.null" (fn #[] #[ret 0 (.optNull tOpt)]) [] .optNone,
  good "const.opt.some" (fn #[] #[ret 0 (.optSome tOpt (cU8 7))]) [] (.optSome (u8 7)),
  good "const.err" (fn #[] #[ret 0 (.err tSet "B")]) [] (.errName "B"),
  good "const.errunion.err" (fn #[] #[ret 0 (.errUnionErr tEU "B")]) [] (.errErr "B"),
  good "const.errunion.ok" (fn #[] #[ret 0 (.errUnionOk tEU (cU8 7))]) [] (.errOk (u8 7)),
  stuckOn "const.errunion.unknown" (fn #[] #[ret 0 (.errUnionErr tEU "Z")]) []]

/-! ## Memory -/

/-- A `u8` local that is a block (its pointer is cast, so its address is taken): instruction 2
is the pointer. -/
def blockLocal (rest : Array Inst) : Func :=
  fn #[tU8] (#[⟨1, tPU8, .alloc⟩, ⟨2, tPU8, .bitcast false (.inst 1)⟩] ++ rest)

/-- A `u8` register local: instruction 1 is its address. -/
def cellLocal (rest : Array Inst) : Func := fn #[tU8] (#[⟨1, tPU8, .alloc⟩] ++ rest)

def store (id : InstId) (p : InstId) (v : Val) : Inst := ⟨id, tVoid, .store (.inst p) v⟩
def load (id : InstId) (t : TyId) (p : InstId) : Inst := ⟨id, t, .load (.inst p)⟩

/-- The struct `S { a: u8, b: u8, c: u32 }` in a block (`block`: the local's pointer is cast) or in a
register local: `b := 9`, `a := 5`, `c := 0x01020304`, then the load of the field `read` at type `t`
through a pointer of type `pt`. -/
def fields (read : Nat) (pt t : TyId) (block : Bool := true) : Func :=
  let s : Val := .inst (if block then 10 else 0)
  fn #[] (#[⟨0, tPS, .alloc⟩] ++ (if block then #[⟨10, tPS, .bitcast false (.inst 0)⟩] else #[]) ++
    #[⟨1, tPU8, .fieldPtr s 1⟩, ⟨2, tPU8, .fieldPtr s 0⟩,
    ⟨3, tPU32, .fieldPtr s 2⟩, store 4 1 (cU8 9), store 5 2 (cU8 5),
    store 6 3 (.int tU32 16909060), ⟨7, pt, .fieldPtr s read⟩, load 8 t 7, ret 9 (.inst 8)])

/-- A function of one pointer or slice parameter of type `pt`, run on the four bytes. -/
def onBytes (name : String) (pt : TyId) (arg : Zig.Ptr → Value) (body : Array Inst) (want : Outcome) :
    Check :=
  ⟨name, withBytes fun p => exec (fn #[pt] body) [arg p], want⟩

def whole (p : Zig.Ptr) : Value := .slice ⟨p, 4⟩

/-- A function of one pointer parameter of type `pt`, run on the two `u32` items `0x11111111`
and `0x22222222` of a block of their own. -/
def onWords (name : String) (pt : TyId) (body : Array Inst) (want : Outcome) : Check :=
  ⟨name, do
    let p ← Zig.allocStack 8 4
    Zig.store 4 p (286331153 : BitVec 32)
    Zig.store 4 (p.elem 4 1) (572662306 : BitVec 32)
    exec (fn #[pt] body) [.ptr p], want⟩

/-- The frame of `f`: its return value is a pointer to its own block local. -/
def escaping : Func :=
  fn #[] #[⟨0, tPU8, .alloc⟩, ⟨1, tPU8, .bitcast false (.inst 0)⟩, store 2 1 (cU8 7), ret 3 (.inst 1)]

/-- A `u8` local that a `bool` is stored in, `op` beside it (of type `t`), and the local's load. -/
def beside (op : Op) (t : TyId) : Func :=
  fn #[tP] #[⟨1, tPU8, .alloc⟩, store 2 1 (.bool true), ⟨3, t, op⟩, load 4 tU8 1, ret 5 (.inst 4)]

def memChecks : List Check := [
  good "mem.block" (blockLocal #[store 3 2 (.inst 0), load 4 tU8 2, ret 5 (.inst 4)]) [u8 7] (u8 7),
  bad "mem.block.undefined" (blockLocal #[load 3 tU8 2, ret 4 (.inst 3)]) [u8 7] .unspecified,
  good "mem.block.last.store" (blockLocal #[store 3 2 (.inst 0), store 4 2 (cU8 9), load 5 tU8 2,
    ret 6 (.inst 5)]) [u8 7] (u8 9),
  bad "mem.block.store.undef" (blockLocal #[store 3 2 (.inst 0), store 4 2 (.undef tU8),
    load 5 tU8 2, ret 6 (.inst 5)]) [u8 7] .unspecified,
  good "mem.block.bool" (fn #[tBool] #[⟨1, tPBool, .alloc⟩, ⟨2, tPBool, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), load 4 tBool 2, ret 5 (.inst 4)]) [.bool true] (.bool true),
  -- A pointer stored in a block and loaded again still points to the four bytes.
  onBytes "mem.block.ptr" tMany .ptr #[⟨1, tPPU8, .alloc⟩, ⟨2, tPPU8, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), load 4 tMany 2, ⟨5, tU8, .ptrElemVal (.inst 4) (cIdx 3)⟩, ret 6 (.inst 5)]
    (.val (u8 40)),
  good "mem.cell" (cellLocal #[store 2 1 (.inst 0), load 3 tU8 1, ret 4 (.inst 3)]) [u8 7] (u8 7),
  bad "mem.cell.undefined" (cellLocal #[load 2 tU8 1, ret 3 (.inst 2)]) [u8 7] .unspecified,
  good "mem.cell.last.store" (cellLocal #[store 2 1 (.inst 0), store 3 1 (cU8 9), load 4 tU8 1,
    ret 5 (.inst 4)]) [u8 7] (u8 9),
  bad "mem.cell.store.undef" (cellLocal #[store 2 1 (.inst 0), store 3 1 (.undef tU8), load 4 tU8 1,
    ret 5 (.inst 4)]) [u8 7] .unspecified,
  -- Two register locals are two cells.
  good "mem.cell.two" (fn #[tU8] #[⟨1, tPU8, .alloc⟩, ⟨2, tPU8, .alloc⟩, store 3 1 (.inst 0),
    store 4 2 (cU8 9), load 5 tU8 1, ret 6 (.inst 5)]) [u8 7] (u8 7),
  stuckOn "mem.cell.type" (cellLocal #[store 2 1 (.bool true), load 3 tU8 1, ret 4 (.inst 3)]) [u8 7],
  good "mem.field.a" (fields 0 tPU8 tU8) [] (u8 5),
  good "mem.field.b" (fields 1 tPU8 tU8) [] (u8 9),
  good "mem.field.c" (fields 2 tPU32 tU32) [] (u32 16909060),
  good "mem.path.a" (fields 0 tPU8 tU8 (block := false)) [] (u8 5),
  good "mem.path.b" (fields 1 tPU8 tU8 (block := false)) [] (u8 9),
  good "mem.path.c" (fields 2 tPU32 tU32 (block := false)) [] (u32 16909060),
  onBytes "mem.ptr.add" tMany .ptr #[⟨1, tMany, .ptrAdd false (.inst 0) (cIdx 2)⟩,
    load 2 tU8 1, ret 3 (.inst 2)] (.val (u8 30)),
  onBytes "mem.ptr.sub" tMany (fun p => .ptr (p.elem 1 3)) #[⟨1, tMany, .ptrAdd true (.inst 0) (cIdx 1)⟩,
    load 2 tU8 1, ret 3 (.inst 2)] (.val (u8 30)),
  onBytes "mem.ptr.add.outside" tMany .ptr #[⟨1, tMany, .ptrAdd false (.inst 0) (cIdx 9)⟩,
    ret 2 (cU8 0)] (.err .illegal),
  onBytes "mem.elem.ptr.slice" tSlice whole #[⟨1, tPU8, .elemPtr (.inst 0) (cIdx 2)⟩,
    load 2 tU8 1, ret 3 (.inst 2)] (.val (u8 30)),
  onBytes "mem.elem.ptr.slice.bounds" tSlice whole #[⟨1, tPU8, .elemPtr (.inst 0) (cIdx 4)⟩,
    ret 2 (cU8 0)] (.err .illegal),
  onBytes "mem.elem.ptr.array" tPArr .ptr #[⟨1, tPU8, .elemPtr (.inst 0) (cIdx 2)⟩,
    load 2 tU8 1, ret 3 (.inst 2)] (.val (u8 30)),
  -- The bound of a pointer to an array is the array's length (`*[2]u8` into the four bytes).
  onBytes "mem.elem.ptr.array.bounds" tPArr2 .ptr #[⟨1, tPU8, .elemPtr (.inst 0) (cIdx 2)⟩,
    ret 2 (cU8 0)] (.err .illegal),
  onWords "mem.elem.ptr.wide" tManyU32 #[⟨1, tPU32, .elemPtr (.inst 0) (cIdx 1)⟩,
    load 2 tU32 1, ret 3 (.inst 2)] (.val (u32 572662306)),
  onWords "mem.ptr.add.wide" tManyU32 #[⟨1, tManyU32, .ptrAdd false (.inst 0) (cIdx 1)⟩,
    load 2 tU32 1, ret 3 (.inst 2)] (.val (u32 572662306)),
  onWords "mem.elem.val.wide" tManyU32 #[⟨1, tU32, .ptrElemVal (.inst 0) (cIdx 1)⟩, ret 2 (.inst 1)]
    (.val (u32 572662306)),
  onBytes "mem.elem.val" tMany .ptr #[⟨1, tU8, .ptrElemVal (.inst 0) (cIdx 2)⟩, ret 2 (.inst 1)]
    (.val (u8 30)),
  onBytes "mem.elem.val.array.last" tPArr .ptr #[⟨1, tU8, .ptrElemVal (.inst 0) (cIdx 3)⟩,
    ret 2 (.inst 1)] (.val (u8 40)),
  onBytes "mem.elem.val.array.bounds" tPArr2 .ptr #[⟨1, tU8, .ptrElemVal (.inst 0) (cIdx 2)⟩,
    ret 2 (.inst 1)] (.err .illegal),
  -- `*[2:0]u8`: the sentinel is an item too, the one after it is not.
  onBytes "mem.elem.val.sentinel" tPArrZ .ptr #[⟨1, tU8, .ptrElemVal (.inst 0) (cIdx 2)⟩,
    ret 2 (.inst 1)] (.val (u8 30)),
  onBytes "mem.elem.val.sentinel.bounds" tPArrZ .ptr #[⟨1, tU8, .ptrElemVal (.inst 0) (cIdx 3)⟩,
    ret 2 (.inst 1)] (.err .illegal),
  onBytes "mem.slice.elem" tSlice whole #[⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 2)⟩,
    ret 2 (.inst 1)] (.val (u8 30)),
  onBytes "mem.slice.elem.last" tSlice whole #[⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 3)⟩,
    ret 2 (.inst 1)] (.val (u8 40)),
  onBytes "mem.slice.elem.bounds" tSlice whole #[⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 4)⟩,
    ret 2 (.inst 1)] (.err .illegal),
  -- A shorter slice of the same bytes: the bound is the slice's length, not the block's.
  onBytes "mem.slice.elem.len" tSlice (fun p => .slice ⟨p, 2⟩)
    #[⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 2)⟩, ret 2 (.inst 1)] (.err .illegal),
  onBytes "mem.slice.len" tSlice (fun p => .slice ⟨p, 3⟩) #[⟨1, tU64, .sliceLen (.inst 0)⟩,
    ret 2 (.inst 1)] (.val (u64 3)),
  onBytes "mem.slice.ptr" tSlice (fun p => .slice ⟨p.elem 1 1, 3⟩) #[⟨1, tMany, .slicePtr (.inst 0)⟩,
    load 2 tU8 1, ret 3 (.inst 2)] (.val (u8 20)),
  -- A length that is not `u64`, and a slice's pointer at a non-pointer type, are ill-typed.
  onBytes "mem.slice.len.type" tSlice whole #[⟨1, tU32, .sliceLen (.inst 0)⟩, ret 2 (.inst 1)] .stuck,
  onBytes "mem.slice.ptr.type" tSlice whole #[⟨1, tU64, .slicePtr (.inst 0)⟩, ret 2 (.inst 1)] .stuck,
  -- A viewed slice reads the view's items, not memory (`Ctx.view`, `Air2Lean.SemView`).
  ⟨"mem.slice.view", withBytes fun p => do
    let f := fn #[tSlice] #[⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 2)⟩, ret 2 (.inst 1)]
    let view : InstId → Option (Array Value) := fun k => if k = 0 then some #[u8 1, u8 2, u8 3, u8 4] else none
    let (e, _) ← (execBody ⟨{ funcs := #[] }, f, [whole p], oracle, view, []⟩ f.body.toList (fun _ => none)).run {}
    match e with
    | .ret v => pure v
    | _ => StateT.lift Sem.stuck, .val (u8 3)⟩,
  -- The frame ends at the return: a pointer to a local of it is dangling afterwards.
  ⟨"mem.frame.freed", do
    match ← exec escaping [] with
    | .ptr p => do pure (.int false 8 (← Zig.load (BitVec 8) 1 p))
    | _ => StateT.lift Sem.stuck, .err .illegal⟩,
  -- Two block locals of one frame are distinct blocks.
  good "mem.frame.two" (fn #[] #[⟨0, tPU8, .alloc⟩, ⟨1, tPU8, .bitcast false (.inst 0)⟩,
    ⟨2, tPU8, .alloc⟩, ⟨3, tPU8, .bitcast false (.inst 2)⟩, store 4 1 (cU8 7), store 5 3 (cU8 9),
    load 6 tU8 1, ret 7 (.inst 6)]) [] (u8 7)]

/-! ## Read-only copies -/

/-- The types of the copy functions, after `types`: `*const u8`, `*const volatile u8`, `**const u8`,
`*const i8`, `*const P`, `*align(2) const u8`, the bit-pointer `*align(1:0:1) const u8`,
`*volatile u8`, `*align(2) u8` and `*const N`. -/
def cp (k : Nat) : TyId := types.size + k
def tCU8 : TyId := cp 0
def tVU8 : TyId := cp 1
def tPCU8 : TyId := cp 2
def tCI8 : TyId := cp 3
def tCP' : TyId := cp 4
def tCU8x2 : TyId := cp 5
def tBitU8 : TyId := cp 6
def tPVU8 : TyId := cp 7
def tPU8x2 : TyId := cp 8
def tCN : TyId := cp 9

def cfn (params : Array TyId) (body : Array Inst) : Func :=
  { fn params body with
    types := types ++ #[.ptr "one" true tU8, .ptr "one" true tU8, .ptr "one" false tCU8,
      .ptr "one" true tI8, .ptr "one" true tP, .ptr "one" true tU8, .ptr "one" true tU8, .ptr "one" false tU8,
      .ptr "one" false tU8, .ptr "one" true tN],
    layouts := layouts ++ #[ptrLayout 1, { ptrLayout 1 with isVolatile := true }, ptrLayout 8,
      ptrLayout 1, ptrLayout 4, ptrLayout 2, { ptrLayout 1 with hostSize := 1 },
      { ptrLayout 1 with isVolatile := true }, ptrLayout 2, ptrLayout 4] }

/-- `const p = &x`: the copy 1 of the parameter 0, and its cast 3 to a const pointer. -/
def copyFn (rest : Array Inst) : Func :=
  cfn #[tU8] (#[⟨1, tPU8, .alloc⟩, store 2 1 (.inst 0), ⟨3, tCU8, .bitcast false (.inst 1)⟩] ++ rest)

/-- The value of `f` and the number of blocks it made: a copy that is a value makes none. -/
def blocks (name : String) (f : Func) (args : List Value) (v : Value) (n : Nat) : Check :=
  ⟨name, do let v ← exec f args; pure (.ofList [v, u64 (← get).blocks.size]),
    .val (.ofList [v, u64 n])⟩

/-- Whether `copyAlloc` admits the copy 1 of `f`. -/
def inClass (name : String) (f : Func) (want : Bool) : Check :=
  ⟨s!"copy.class.{name}", pure (.bool (copyAlloc f 1 tPU8)), .val (.bool want)⟩

/-- A constant of every kind that names no instruction. -/
def constants : List (String × Val) := [
  ("int", cU8 7), ("float", .float tU32 0), ("bool", .bool true), ("void", .void), ("undef", .undef tU8),
  ("func", .func "arms.pair" false none), ("null", .optNull tOpt), ("some", .optSome tOpt (cU8 7)),
  ("err", .err tSet "A"), ("union.err", .errUnionErr tEU "A"), ("union.ok", .errUnionOk tEU (cU8 7)),
  ("enum", .enumTag tU8 1), ("tagged", .unionVal tP 0 (cU8 7)), ("agg", .agg tP #[cU8 7, cU8 9]),
  ("agg.empty", .agg tP #[]), ("global", .ptrConst tPU8 0 0), ("ptr.null", .ptrNull tPU8),
  ("ptr.other", .ptrOther tPU8 "nav"), ("ptr.int", .ptrInt tPU8 4096),
  ("slice", .sliceConst tMany (.ptrConst tPU8 0 0) (cIdx 1))]

/-- A constant of every composite kind with `p` in each of its parts. -/
def partsOf (p : Val) : List (String × Val) := [
  ("some", .optSome tOpt p), ("union.ok", .errUnionOk tEU p), ("tagged", .unionVal tP 0 p),
  ("agg.first", .agg tP #[p, cU8 9]), ("agg.last", .agg tP #[cU8 9, p]),
  ("agg.deep", .agg tP #[cU8 9, .agg tP #[cU8 9, .unionVal tP 0 p]]),
  ("slice.ptr", .sliceConst tMany p (cIdx 1)), ("slice.len", .sliceConst tMany (.ptrConst tPU8 0 0) p)]

/-- Whether `regAlloc` admits the local 1 of `f`. -/
def inRegs (name : String) (f : Func) (want : Bool) : Check :=
  ⟨s!"reg.class.{name}", pure (.bool (f.allInsts.any fun i => i.id == 1 && regAlloc f 1 i.ty)), .val (.bool want)⟩

/-- A local 1 that only a store and a load use, then `rest`. -/
def localFn (rest : Array Inst) : Func :=
  fn #[tU8] (#[⟨1, tPU8, .alloc⟩, store 2 1 (.inst 0), load 3 tU8 1] ++ rest)

/-- A local 1 of the type `N { p: P, on: bool }`, whose field `p.x` holds the parameter, then `rest`:
4 is the pointer to `p`, 5 that to `p.x`, 6 that to `p.y`, 7 that to `on`. -/
def pathFn (rest : Array Inst) (r : TyId := tU8) : Func :=
  { fn #[tU8] (#[⟨1, tPN, .alloc⟩, ⟨4, tPP, .fieldPtr (.inst 1) 0⟩, ⟨5, tPU8, .fieldPtr (.inst 4) 0⟩,
    ⟨6, tPU32, .fieldPtr (.inst 4) 1⟩, ⟨7, tPBool, .fieldPtr (.inst 1) 1⟩, store 3 5 (.inst 0)] ++ rest) with ret := r }

/-- Every operation that takes an operand, on `p`: none but a `load` may take a copy's cast. -/
def usesOf (p : Val) : List (String × Op) := [
  ("arith", .arith .add .wrap p p), ("overflow", .withOverflow .add (cU8 1) p),
  ("shl.overflow", .shlWithOverflow (cU8 1) p), ("div", .div .divExact (cU8 1) p),
  ("divFloat", .divFloat (cU8 1) p), ("minMax", .minMax true (cU8 1) p), ("bit", .bit .and (cU8 1) p),
  ("shift", .shift .shl (cU8 1) p), ("count", .countBits .clz p), ("permute", .permuteBits .bitReverse p),
  ("not", .not p), ("compare", .cmp .eq (cU8 1) p), ("boolAnd", .boolAnd (.bool true) p), ("boolOr", .boolOr (.bool true) p),
  ("intCast", .intCast false p), ("trunc", .trunc p), ("cast", .bitcast false p),
  ("splat", .splat p), ("select", .select (.bool true) (cU8 1) p), ("shuffle", .shuffle (cU8 1) (some p) #[]),
  ("shuffle.mask", .shuffle (cU8 1) none #[.value p]), ("vectorStore", .vectorStoreElem (cU8 1) (cU8 1) p),
  ("isNull", .isNull p), ("isNonNull", .isNonNull p), ("optPayload", .optPayload p),
  ("wrapOptional", .wrapOptional p), ("isNullPtr", .isNullPtr true p),
  ("optPayloadPtr", .optPayloadPtr false p), ("isErrPtr", .isErrPtr true p),
  ("errPayloadPtr", .errPayloadPtr false p), ("errCodePtr", .errCodePtr p), ("isErr", .isErr p),
  ("isNonErr", .isNonErr p), ("errPayload", .errPayload p), ("errCode", .errCode p),
  ("wrapErrPayload", .wrapErrPayload p), ("wrapErr", .wrapErr p), ("unionTag", .unionTag p),
  ("unionInit", .unionInit 0 p), ("structFieldVal", .structFieldVal p 0),
  ("arrayElemVal", .arrayElemVal p (cIdx 0)), ("fieldPtr", .fieldPtr p 0),
  ("fieldParentPtr", .fieldParentPtr p 0), ("setUnionTag", .setUnionTag p (cU8 0)), ("retLoad", .retLoad p),
  ("store.of", .store (.inst 0) p), ("store.through", .store p (.inst 0)),
  ("store.const", .store p (cU8 9)), ("atomicLoad", .atomicLoad p .seqCst),
  ("atomicStore", .atomicStore p (cU8 9) .seqCst), ("atomicStore.of", .atomicStore (cU8 9) p .seqCst),
  ("atomicRmw", .atomicRmw .add .seqCst p (cU8 1)),
  ("cmpxchg", .cmpxchg false p (cU8 1) (cU8 2) .seqCst .seqCst), ("ptrAdd", .ptrAdd false p (cIdx 0)),
  ("elemPtr", .elemPtr p (cIdx 0)), ("ptrElemVal", .ptrElemVal p (cIdx 0)), ("slice", .slice p (cIdx 1)),
  ("sliceLen", .sliceLen p), ("slicePtr", .slicePtr p), ("sliceElemVal", .sliceElemVal p (cIdx 0)),
  ("arrayToSlice", .arrayToSlice p), ("sliceFieldPtr", .sliceFieldPtr true p), ("memset", .memset p (cU8 0)),
  ("memcpy.to", .memcpy false p (cU8 0)), ("memcpy.from", .memcpy false (cU8 0) p), ("tagName", .tagName p),
  ("errorName", .errorName p), ("isNamedEnum", .isNamedEnum p), ("libm", .libm .sin p),
  ("fastUn", .fastUn .neg p), ("fastBin", .fastBin .quot (cU8 1) p), ("aggregate", .aggregateInit #[cU8 0, p]),
  ("callee", .call p #[]), ("pass", .call (.func "arms.pair" false none) #[.inst 0, p]),
  ("block.result", .block #[⟨5, tNoret, .br 4 p⟩]), ("loop.result", .loop #[⟨5, tNoret, .br 4 p⟩]),
  ("condBr", .condBr p #[] #[]), ("condBr.then", .condBr (.bool true) #[ret 5 p] #[]),
  ("condBr.else", .condBr (.bool true) #[] #[ret 5 p]), ("switch", .switchBr p #[] #[]),
  ("switch.item", .switchBr (cU8 0) #[⟨#[p], #[], #[]⟩] #[]),
  ("switch.range", .switchBr (cU8 0) #[⟨#[], #[(cU8 0, p)], #[]⟩] #[]),
  ("switch.case", .switchBr (cU8 0) #[⟨#[], #[], #[ret 5 p]⟩] #[]),
  ("switch.else", .switchBr (cU8 0) #[] #[ret 5 p]), ("loopSwitch", .loopSwitchBr p #[] #[]),
  ("dispatch", .switchDispatch 4 p), ("try", .«try» p #[]), ("try.body", .«try» (cU8 0) #[ret 5 p]),
  ("tryPtr", .tryPtr p #[]), ("tryPtr.body", .tryPtr (cU8 0) #[ret 5 p]), ("return", .ret p),
  ("asm.in", .asm "" false #[] #[] #[⟨"r", "", some p⟩]), ("asm.out", .asm "" false #[] #[⟨"=r", "", some p⟩] #[]),
  ("constant", .wrapErr (.optSome tCU8 p))] ++ (partsOf p).map fun (n, v) => (s!"constant.{n}", .aggregateInit #[v])

/-- `const p = &x.*; x.* = 9;` then `rest`, for a pointer `x` to a byte 7: 2 is the copy. -/
def copyOfPlace (rest : Array Inst) : Check → Check := fun ck =>
  { ck with run := do
      let p ← Zig.allocStack 1 1
      Zig.store 1 p (7 : BitVec 8)
      exec (cfn #[tPU8] (#[load 1 tU8 0, ⟨2, tPU8, .alloc⟩, store 3 2 (.inst 1),
        ⟨4, tCU8, .bitcast false (.inst 2)⟩, store 5 0 (cU8 9)] ++ rest)) [.ptr p] }

/-- The types of a copied slice after those of `cfn`: `*const []u8`, `*const u64`, `*const u32`,
`*align(16) const u64`, `*const [*]u8`, `*align(16) []u8`, `*align(16) const []u8`, `*const i64`, `i64`,
`*align(4) const u64`, then types of a wrong item pointer, `[*]i8`, `[*]align(2) u8`, `[*]allowzero u8` and
`*volatile u8`, each after its `*const`, and `*align(16) const [*]u8` and `*align(4) const [*]u8`. -/
def lenTy (k : Nat) : TyId := cp (10 + k)
def lenTypes : Array Ty := #[
  .ptr "one" true tSlice, .ptr "one" true tU64, .ptr "one" true tU32, .ptr "one" true tU64, .ptr "one" true tMany,
  .ptr "one" false tSlice, .ptr "one" true tSlice, .ptr "one" true (lenTy 8), .int true 64,
  .ptr "one" true tU64, .ptr "one" true (lenTy 11), .ptr "many" false tI8, .ptr "one" true (lenTy 13), .ptr "many" false tU8,
  .ptr "one" true (lenTy 15), .ptr "many" false tU8, .ptr "one" true (lenTy 17), .ptr "many" false tU8,
  .ptr "one" true tMany, .ptr "one" true tMany]
def lenLayouts : Array Layout := #[ptrLayout 8, ptrLayout 8, ptrLayout 4, ptrLayout 16, ptrLayout 8,
  ptrLayout 16, ptrLayout 16, ptrLayout 8, { size := some 8, align := some 8 }, ptrLayout 4,
  ptrLayout 8, ptrLayout 1, ptrLayout 8, ptrLayout 2, ptrLayout 8, nullLayout 1, ptrLayout 8,
  { ptrLayout 1 with isVolatile := true }, ptrLayout 16, ptrLayout 4]

/-- `const p = &s` for the parameter 0 of the type `t`: the copy 1 of the pointer type `pt`, its cast 3 to `ct`,
then `rest`. -/
def lenFn (rest : Array Inst) (t : TyId := tSlice) (pt : TyId := tPSlice) (ct : TyId := lenTy 0) : Func :=
  let f := cfn #[t] (#[⟨1, pt, .alloc⟩, store 2 1 (.inst 0), ⟨3, ct, .bitcast false (.inst 1)⟩] ++ rest)
  { f with types := f.types ++ lenTypes, layouts := f.layouts ++ lenLayouts }

/-- `p.len` for the copy: the pointer 4 of the type `rt` to the length of the slice at `base`, and its `load`. -/
def lenRead (rt t : TyId) (base : InstId := 3) (len : Bool := true) : Array Inst :=
  #[⟨4, rt, .sliceFieldPtr len (.inst base)⟩, load 5 t 4, ret 6 (.inst 5)]

/-- `f` for a 32-bit target. -/
def on32 (f : Func) : Func := { f with dialect := { f.dialect with ptrBytes := 4 } }

/-- Whether `copyAlloc` admits the copy 1, of the pointer type `pt`, of a slice. -/
def lenClass (name : String) (f : Func) (want : Bool) (pt : TyId := tPSlice) : Check :=
  ⟨s!"copy.class.len.{name}", pure (.bool (copyAlloc f 1 pt)), .val (.bool want)⟩

/-- The length and the item pointer of a read-only copy of a slice (`Sem.lenPart?`, `Sem.itemsPart?`). -/
def copyLenChecks : List Check :=
  let s : Value := .slice ⟨⟨none, 4096⟩, 3⟩
  [blocks "copy.len" (lenFn (lenRead (lenTy 1) tU64)) [s] (u64 3) 0,
  blocks "copy.len.32" (on32 (lenFn (lenRead (lenTy 2) tU32))) [s] (u32 3) 0,
  -- As `slice_len` gives it.
  blocks "copy.len.val.32" (on32 (lenFn #[⟨4, tU32, .sliceLen (.inst 0)⟩, ret 5 (.inst 4)])) [s] (u32 3) 0,
  lenClass "value" (lenFn (lenRead (lenTy 1) tU64)) true,
  lenClass "value.32" (on32 (lenFn (lenRead (lenTy 2) tU32))) true,
  -- The item pointer, as `slice_ptr` gives it.
  blocks "copy.items" (lenFn (lenRead (lenTy 4) tMany (len := false))) [s] (.ptr ⟨none, 4096⟩) 0,
  blocks "copy.items.32" (on32 (lenFn (lenRead (lenTy 4) tMany (len := false)))) [s] (.ptr ⟨none, 4096⟩) 0,
  blocks "copy.items.val" (lenFn #[⟨4, tMany, .slicePtr (.inst 0)⟩, ret 5 (.inst 4)]) [s] (.ptr ⟨none, 4096⟩) 0,
  lenClass "items" (lenFn (lenRead (lenTy 4) tMany (len := false))) true,
  lenClass "items.laxer" (lenFn (lenRead (lenTy 19) tMany (len := false)) (pt := lenTy 5) (ct := lenTy 6)) true (lenTy 5),
  -- Not one to other items, at another alignment, with an address zero or `volatile`, a pointer that claims a
  -- stricter alignment than the copy has, and an item pointer that is written, passed on or no slice's.
  lenClass "items.other" (lenFn (lenRead (lenTy 10) (lenTy 11) (len := false))) false,
  lenClass "items.align" (lenFn (lenRead (lenTy 12) (lenTy 13) (len := false))) false,
  lenClass "items.zero" (lenFn (lenRead (lenTy 14) (lenTy 15) (len := false))) false,
  lenClass "items.volatile" (lenFn (lenRead (lenTy 16) (lenTy 17) (len := false))) false,
  lenClass "items.stricter" (lenFn (lenRead (lenTy 18) tMany (len := false))) false,
  lenClass "items.struct" (lenFn (lenRead (lenTy 4) tMany (len := false)) (t := tP) (pt := tPP) (ct := tCP')) false tPP,
  lenClass "items.itself" (lenFn (lenRead (lenTy 4) tMany (base := 1) (len := false))) false,
  lenClass "items.stored" (lenFn #[⟨4, lenTy 4, .sliceFieldPtr false (.inst 3)⟩, store 5 4 (.inst 4)]) false,
  lenClass "items.passed" (lenFn #[⟨4, lenTy 4, .sliceFieldPtr false (.inst 3)⟩, ⟨5, tU64, .bitcast false (.inst 4)⟩]) false,
  ⟨"reg.class.items", pure (.bool (let f := lenFn (lenRead (lenTy 4) tMany (base := 1) (len := false))
    regAlloc { f with body := f.body.filter (·.id != 3) } 1 tPSlice)), .val (.bool false)⟩,
  -- The length as an item pointer, a length of another width or sign, a pointer that claims an alignment that the
  -- length's place does not have, a base that is no slice, and a length that is written or passed on.
  lenClass "items.length" (lenFn (lenRead (lenTy 1) tU64 (len := false))) false,
  lenClass "narrow" (lenFn (lenRead (lenTy 2) tU32)) false,
  lenClass "wide.32" (on32 (lenFn (lenRead (lenTy 9) tU64))) false,
  lenClass "signed" (lenFn (lenRead (lenTy 7) (lenTy 8))) false,
  lenClass "align.offset" (lenFn (lenRead (lenTy 3) tU64) (pt := lenTy 5) (ct := lenTy 6)) false (lenTy 5),
  lenClass "align.laxer" (lenFn (lenRead (lenTy 1) tU64) (pt := lenTy 5) (ct := lenTy 6)) true (lenTy 5),
  lenClass "struct" (lenFn (lenRead (lenTy 9) tU64) (t := tP) (pt := tPP) (ct := tCP')) false tPP,
  lenClass "itself" (lenFn (lenRead (lenTy 1) tU64 (base := 1))) false,
  lenClass "stored" (lenFn #[⟨4, tPU64, .sliceFieldPtr true (.inst 3)⟩, store 5 4 (cIdx 9)]) false,
  lenClass "passed" (lenFn #[⟨4, lenTy 1, .sliceFieldPtr true (.inst 3)⟩, ⟨5, tU64, .bitcast false (.inst 4)⟩]) false,
  -- Read before the copy's store, it has no value.
  stuckOn "copy.len.before" (let f := lenFn #[]; { f with body := #[⟨0, tSlice, .arg 0⟩, ⟨1, tPSlice, .alloc⟩,
    ⟨3, lenTy 0, .bitcast false (.inst 1)⟩, ⟨4, lenTy 1, .sliceFieldPtr true (.inst 3)⟩, load 5 tU64 4,
    store 2 1 (.inst 0), ret 6 (.inst 5)] }) [s],
  -- In a block, the length is at its place.
  blocks "copy.len.block" (lenFn #[⟨4, tPU64, .sliceFieldPtr true (.inst 3)⟩, store 5 4 (cIdx 9),
    ⟨6, lenTy 1, .sliceFieldPtr true (.inst 3)⟩, load 7 tU64 6, ret 8 (.inst 7)]) [s] (u64 9) 1]

/-- A local 1 that is written twice, read through its cast 3 to a const pointer, then `rest`. -/
def constFn (rest : Array Inst) : Func := copyFn (#[store 20 1 (cU8 9)] ++ rest)

/-- A local 1 of the type `P` whose fields are written one by one, its cast 3 to a const pointer, then `rest`. -/
def constPathFn (rest : Array Inst) (r : TyId := tU32) : Func :=
  { cfn #[tU32] (#[⟨1, tPP, .alloc⟩, ⟨20, tPU8, .fieldPtr (.inst 1) 0⟩, store 21 20 (cU8 7),
    ⟨22, tPU32, .fieldPtr (.inst 1) 1⟩, store 23 22 (.inst 0), ⟨3, tCP', .bitcast false (.inst 1)⟩] ++ rest) with ret := r }

/-- A local 1 of a slice that is written twice, then `rest`. -/
def lenLocal (rest : Array Inst) : Func :=
  let f := lenFn (#[store 20 1 (.inst 0)] ++ rest)
  { f with body := f.body.filter (·.id != 3) }

/-- A register local that is read through a const pointer or the pointer to its length (`Sem.readStep`). -/
def valueChecks : List Check :=
  let s : Value := .slice ⟨⟨none, 4096⟩, 3⟩
  [blocks "reg.const" (constFn #[load 4 tU8 3, ret 5 (.inst 4)]) [u8 7] (u8 9) 0,
  -- A store after the cast is seen through it.
  blocks "reg.const.later" (constFn #[load 4 tU8 3, store 5 1 (.inst 0), load 6 tU8 3,
    ⟨7, tU8, .arith .sub .wrap (.inst 4) (.inst 6)⟩, ret 8 (.inst 7)]) [u8 7] (u8 2) 0,
  blocks "reg.const.twice" (constFn #[⟨4, tCU8, .bitcast false (.inst 3)⟩, load 5 tU8 4, ret 6 (.inst 5)]) [u8 7] (u8 9) 0,
  blocks "reg.const.path" (constPathFn #[⟨4, tPU32, .fieldPtr (.inst 3) 1⟩, load 5 tU32 4, ret 6 (.inst 5)])
    [u32 9] (u32 9) 0,
  blocks "reg.const.whole" (constPathFn #[load 4 tP 3, ret 5 (.inst 4)] tP) [u32 9] (.ofList [u8 7, u32 9]) 0,
  bad "reg.const.undef" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, ⟨3, tCU8, .bitcast false (.inst 1)⟩, load 4 tU8 3, ret 5 (.inst 4)])
    [u8 7] .unspecified,
  inRegs "const" (constFn #[load 4 tU8 3]) true,
  inRegs "const.part" (pathFn #[⟨8, tPU8, .bitcast false (.inst 5)⟩]) false,
  inRegs "const.mutable" (constFn #[⟨4, tPU8, .bitcast false (.inst 1)⟩]) false,
  inRegs "const.volatile" (constFn #[⟨4, tVU8, .bitcast false (.inst 1)⟩]) false,
  inRegs "const.pointee" (constFn #[⟨4, tCI8, .bitcast false (.inst 1)⟩]) false,
  inRegs "const.bits" (constFn #[⟨4, tBitU8, .bitcast false (.inst 1)⟩]) false,
  inRegs "const.align" (constFn #[⟨4, tCU8x2, .bitcast false (.inst 1)⟩]) false,
  inRegs "const.address" (constFn #[⟨4, tU64, .bitcast false (.inst 1)⟩]) false,
  inRegs "const.path" (constPathFn #[⟨4, tPU32, .fieldPtr (.inst 3) 1⟩, load 5 tU32 4]) true,
  inRegs "const.path.stored" (constPathFn #[⟨4, tPU32, .fieldPtr (.inst 3) 1⟩, store 5 4 (.inst 0)]) false,
  inRegs "const.path.passed" (constPathFn #[⟨4, tPU32, .fieldPtr (.inst 3) 1⟩, ⟨5, tU64, .bitcast false (.inst 4)⟩]) false,
  blocks "reg.const.block" (constFn #[store 4 3 (cU8 5), load 5 tU8 3, ret 6 (.inst 5)]) [u8 7] (u8 5) 1,
  -- The length of a slice.
  blocks "reg.len" (lenLocal (lenRead (lenTy 1) tU64 (base := 1))) [s] (u64 3) 0,
  blocks "reg.len.32" (on32 (lenLocal (lenRead (lenTy 2) tU32 (base := 1)))) [s] (u32 3) 0,
  inRegs "len" (lenLocal (lenRead tPU64 tU64 (base := 1))) true,
  inRegs "len.stored" (lenLocal #[⟨4, tPU64, .sliceFieldPtr true (.inst 1)⟩, store 5 4 (cIdx 9)]) false,
  inRegs "len.passed" (lenLocal #[⟨4, tPU64, .sliceFieldPtr true (.inst 1)⟩, ⟨5, tU64, .bitcast false (.inst 4)⟩]) false,
  inRegs "len.narrow" (lenLocal (lenRead (lenTy 2) tU32 (base := 1))) false,
  inRegs "items.local" (lenLocal (lenRead (lenTy 4) tMany (base := 1) (len := false))) false] ++
  (usesOf (.inst 3)).map fun (n, op) => inRegs s!"const.use.{n}" (constFn #[⟨4, tU8, op⟩]) false

/-- Field pointers of Sema's placeholder, an `undefined` pointer (`Sem.undefField`). -/
def undefFieldChecks : List Check :=
  let hole (pt rt : TyId) (rest : Array Inst) : Func :=
    fn #[] (#[⟨0, pt, .bitcast false (cIdx 0)⟩, ⟨1, rt, .fieldPtr (.inst 0) 1⟩] ++ rest)
  -- A field of an optional's payload, which has no offset by the optional's type, and a field of that.
  [good "undef.field.payload" (hole tPOpt tPU8 #[ret 2 (cU8 7)]) [] (u8 7),
  good "undef.field.nested" (hole tPOpt tPP #[⟨2, tPU8, .fieldPtr (.inst 1) 5⟩, ret 3 (cU8 7)]) [] (u8 7),
  -- No access through one has a value, its type is a pointer type, and any other base is stuck.
  bad "undef.field.load" (hole tPOpt tPU8 #[load 2 tU8 1, ret 3 (.inst 2)]) [] .illegal,
  stuckOn "undef.field.type" (hole tPOpt tU8 #[ret 2 (cU8 7)]) [],
  stuckOn "undef.field.base" (fn #[tPOpt] #[⟨1, tPU8, .fieldPtr (.inst 0) 1⟩, ret 2 (cU8 7)]) [.ptr ⟨none, 4096⟩]]

/-- The coverage's `noMemPtr` of the address 3 (a cast of the `alloc` 1) in `copyFn rest`. -/
def noMem (name : String) (rest : Array Inst) (want : Bool) : Check :=
  let f := copyFn rest
  ⟨s!"copy.nomem.{name}", pure (.bool (noMemPtr f (fun k => f.body.find? (·.id == k)) 9 3)), .val (.bool want)⟩

def copyChecks : List Check :=
  -- No access through the address of a copy is one of memory, but through that of a block.
  [noMem "copy" #[load 4 tU8 3, ret 5 (.inst 4)] true,
  noMem "block" #[⟨4, tU64, .bitcast false (.inst 3)⟩, load 5 tU8 3, ret 6 (.inst 5)] false,
  blocks "copy.value" (copyFn #[load 4 tU8 3, ret 5 (.inst 4)]) [u8 7] (u8 7) 0,
  blocks "copy.twice" (copyFn #[load 4 tU8 3, ⟨5, tCU8, .bitcast false (.inst 1)⟩, load 6 tU8 5,
    ⟨7, tU8, .arith .add .wrap (.inst 4) (.inst 6)⟩, ret 8 (.inst 7)]) [u8 7] (u8 14) 0,
  blocks "copy.debug" (copyFn #[⟨4, tVoid, .dbg (some "p") (some (.inst 3))⟩, load 5 tU8 3,
    ret 6 (.inst 5)]) [u8 7] (u8 7) 0,
  -- A struct with padding: the same value from the copy and from a block.
  blocks "copy.struct" (cfn #[tP] #[⟨1, tPP, .alloc⟩, store 2 1 (.inst 0), ⟨3, tCP', .bitcast false (.inst 1)⟩,
    load 4 tP 3, ret 5 (.inst 4)]) [.ofList [u8 7, u32 9]] (.ofList [u8 7, u32 9]) 0,
  -- A field of the copy, read through a pointer to it, or to a field of a field.
  blocks "copy.path.second" (cfn #[tP] #[⟨1, tPP, .alloc⟩, store 2 1 (.inst 0), ⟨3, tCP', .bitcast false (.inst 1)⟩,
    ⟨4, tPU32, .fieldPtr (.inst 3) 1⟩, load 5 tU32 4, ret 6 (.inst 5)]) [.ofList [u8 7, u32 9]] (u32 9) 0,
  blocks "copy.path.nested" (cfn #[tN] #[⟨1, tPN, .alloc⟩, store 2 1 (.inst 0), ⟨3, tCN, .bitcast false (.inst 1)⟩,
    ⟨4, tPP, .fieldPtr (.inst 3) 0⟩, ⟨5, tPU32, .fieldPtr (.inst 4) 1⟩, load 6 tU32 5, ret 7 (.inst 6)])
    [.ofList [.ofList [u8 7, u32 9], .bool true]] (u32 9) 0,
  -- One that is written through, or passed on, leaves the copy a block.
  blocks "copy.path.escapes" (cfn #[tP] #[⟨1, tPP, .alloc⟩, store 2 1 (.inst 0), ⟨3, tCP', .bitcast false (.inst 1)⟩,
    ⟨4, tPU32, .fieldPtr (.inst 3) 1⟩, store 5 4 (.int tU32 5), load 6 tU32 4, ret 7 (.inst 6)])
    [.ofList [u8 7, u32 9]] (u32 5) 1,
  blocks "copy.block.struct" (cfn #[tP] #[⟨1, tPP, .alloc⟩, store 2 1 (.inst 0),
    ⟨3, tPP, .bitcast false (.inst 1)⟩, load 4 tP 3, ret 5 (.inst 4)]) [.ofList [u8 7, u32 9]]
    (.ofList [u8 7, u32 9]) 1,
  -- The class: a use of the copy or of a cast that is not listed there leaves the copy a block.
  inClass "value" (copyFn #[load 4 tU8 3, ret 5 (.inst 4)]) true,
  inClass "unread" (copyFn #[]) true,
  inClass "load.itself" (copyFn #[load 4 tU8 1]) false,
  inClass "second.store" (copyFn #[store 4 1 (.inst 0)]) false,
  inClass "no.store" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, ⟨3, tCU8, .bitcast false (.inst 1)⟩]) false,
  inClass "store.constant" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (cU8 7),
    ⟨3, tCU8, .bitcast false (.inst 1)⟩]) false,
  inClass "store.itself" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (.inst 1)]) false,
  inClass "cast.mutable" (copyFn #[⟨4, tPU8, .bitcast false (.inst 1)⟩]) false,
  inClass "cast.volatile" (copyFn #[⟨4, tVU8, .bitcast false (.inst 1)⟩]) false,
  inClass "cast.pointee" (copyFn #[⟨4, tCI8, .bitcast false (.inst 1)⟩]) false,
  inClass "cast.bits" (copyFn #[⟨4, tBitU8, .bitcast false (.inst 1)⟩]) false,
  inClass "cast.align" (copyFn #[⟨4, tCU8x2, .bitcast false (.inst 1)⟩]) false,
  ⟨"copy.class.align.laxer", pure (.bool (copyAlloc (cfn #[tU8] #[⟨1, tPU8x2, .alloc⟩, store 2 1 (.inst 0),
    ⟨3, tCU8, .bitcast false (.inst 1)⟩]) 1 tPU8x2)), .val (.bool true)⟩,
  ⟨"copy.class.volatile", pure (.bool (copyAlloc (cfn #[tU8] #[⟨1, tPVU8, .alloc⟩, store 2 1 (.inst 0)])
    1 tPVU8)), .val (.bool false)⟩,
  inClass "cast.address" (copyFn #[⟨4, tU64, .bitcast false (.inst 1)⟩]) false,
  -- Inline assembly that names other instructions only is no use.
  inClass "asm.others" (copyFn #[load 4 tU8 3,
    ⟨5, tU8, .asm "" true #["memory"] #[⟨"=r", "", none⟩, ⟨"=*m", "", some (.inst 0)⟩] #[⟨"r", "", some (.inst 4)⟩]⟩]) true,
  -- Neither is an operation without an operand, nor a dispatch of another value.
  inClass "nav" (copyFn #[⟨4, tPU8, .runtimeNavPtr 0⟩]) true, inClass "retAddr" (copyFn #[⟨4, tU64, .retAddr⟩]) true,
  inClass "dispatch.others" (copyFn #[⟨4, tNoret, .switchDispatch 4 (.inst 0)⟩]) true,
  inRegs "alone" (localFn #[]) true, inRegs "pass" (localFn #[⟨4, tU8, .wrapOptional (.inst 1)⟩]) false,
  -- A field pointer that a load and a store use keeps the local a register, also one of a field of a
  -- field; one that is used otherwise, or that is no pointer to that field, does not.
  inRegs "path" (pathFn #[]) true, inRegs "path.escapes" (pathFn #[⟨8, tU64, .bitcast false (.inst 5)⟩]) false,
  inRegs "path.stored" (pathFn #[⟨8, tPPU8, .alloc⟩, store 9 8 (.inst 5)]) false,
  inRegs "path.type" (pathFn #[⟨8, tPU32, .fieldPtr (.inst 4) 0⟩]) false,
  inRegs "path.field" (pathFn #[⟨8, tPU8, .fieldPtr (.inst 4) 2⟩]) false,
  -- Nor does one whose type claims an alignment that its base, or its offset, does not give.
  inRegs "path.align.two" { pathFn #[] with layouts := layouts.set! tPU8 (ptrLayout 2) } true,
  -- (`y` is at offset 0, which every alignment divides: only the base's alignment tells.)
  inRegs "path.align.base" { pathFn #[] with layouts := layouts.set! tPU32 (ptrLayout 8) } false,
  inRegs "path.align.offset" { pathFn #[] with layouts := (layouts.set! tPU8 (ptrLayout 4)).set! tP (
    { size := some 8, align := some 4, offsets := #[5, 0] }) } false,
  -- The parts of an undefined local that no store wrote stay undefined.
  blocks "path.nested" (pathFn #[load 8 tU8 5, ret 9 (.inst 8)]) [u8 7] (u8 7) 0,
  blocks "path.whole" (pathFn #[store 8 6 (.int tU32 9), store 9 7 (.bool true), load 10 tN 1,
    ret 11 (.inst 10)] tN) [u8 7] (.ofList [.ofList [u8 7, u32 9], .bool true]) 0,
  blocks "path.over" (pathFn #[store 8 1 (.agg tN #[.agg tP #[cU8 1, .int tU32 9], .bool true]), store 9 5 (.inst 0),
    load 10 tN 1, ret 11 (.inst 10)] tN) [u8 7] (.ofList [.ofList [u8 7, u32 9], .bool true]) 0,
  bad "path.unset" (pathFn #[load 8 tU32 6, ret 9 (.inst 8)] tU32) [u8 7] .unspecified,
  bad "path.unset.field" (pathFn #[load 8 tP 4, ret 9 (.inst 8)] tP) [u8 7] .unspecified,
  bad "path.undef" (pathFn #[store 8 1 (.undef tN), load 9 tU8 5, ret 10 (.inst 9)]) [u8 7] .unspecified,
  bad "path.undef.field" (pathFn #[store 8 5 (.undef tU8), load 9 tU8 5, ret 10 (.inst 9)]) [u8 7] .unspecified,
  stuckOn "path.type" (pathFn #[store 8 5 (.bool true), load 9 tU8 5, ret 10 (.inst 9)]) [u8 7],
  -- Neither class counts a constant as a use, and the local is no block.
  blocks "reg.agg.elsewhere" (localFn #[⟨4, tPP, .alloc⟩, store 5 4 (.agg tP #[cU8 7, .int tU32 9]), ret 6 (.inst 3)])
    [u8 7] (u8 7) 0,
  blocks "copy.agg.elsewhere" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (.inst 0), ⟨3, tCU8, .bitcast false (.inst 1)⟩,
    ⟨4, tPP, .alloc⟩, store 5 4 (.agg tP #[cU8 7, .int tU32 9]), load 6 tU8 3, ret 7 (.inst 6)]) [u8 7] (u8 7) 0] ++
  constants.flatMap (fun (n, v) =>
    let use : Inst := ⟨9, tU8, .call (.func "arms.pair" false none) #[v]⟩
    [inClass s!"beside.{n}" (copyFn #[use]) true, inRegs s!"beside.{n}" (localFn #[use]) true]) ++
  (partsOf (.inst 1)).map (fun (n, v) =>
    inRegs s!"in.{n}" (localFn #[⟨9, tU8, .call (.func "arms.pair" false none) #[v]⟩]) false) ++
  (usesOf (.inst 3)).map (fun (n, op) => inClass n (copyFn #[⟨4, tU8, op⟩]) false) ++
  (usesOf (.inst 1)).filterMap (fun (n, op) =>
    if n == "cast" then none else some (inClass s!"{n}.itself" (copyFn #[⟨4, tU8, op⟩]) false)) ++
  -- Outside the class the copy has its meaning as a block.
  [blocks "copy.block.mutable" (copyFn #[⟨4, tPU8, .bitcast false (.inst 1)⟩, store 5 4 (cU8 9), load 6 tU8 3,
    ret 7 (.inst 6)]) [u8 7] (u8 9) 1,
  -- A cast to a stricter alignment is illegal at a misaligned address, whether it is read or not.
  ⟨"copy.block.align", do
    modify fun m => { m with place := { propose := fun _ => some 65537 } }
    exec (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (.inst 0), ⟨3, tCU8x2, .bitcast false (.inst 1)⟩,
      load 4 tU8 3, ret 5 (.inst 4)]) [u8 7], .err .illegal⟩,
  blocks "copy.block.second.store" (copyFn #[⟨4, tU8, .arith .add .wrap (.inst 0) (cU8 1)⟩,
    store 5 1 (.inst 4), load 6 tU8 3, ret 7 (.inst 6)]) [u8 7] (u8 8) 0,
  blocks "copy.block.through" (copyFn #[store 4 3 (cU8 9), load 5 tU8 3, ret 6 (.inst 5)]) [u8 7] (u8 9) 1,
  blocks "copy.block.compare" (copyFn #[⟨4, tBool, .cmp .eq (.inst 3) (.inst 3)⟩, ret 5 (.inst 4)]) [u8 7]
    (.bool true) 1,
  blocks "copy.block.address" (copyFn #[⟨4, tU64, .bitcast false (.inst 3)⟩,
    ⟨5, tBool, .cmp .eq (.inst 4) (cIdx 0)⟩, ret 6 (.inst 5)]) [u8 7] (.bool false) 1,
  blocks "copy.block.stored" (copyFn #[⟨4, tPCU8, .alloc⟩, store 5 4 (.inst 3), load 6 tCU8 4, load 7 tU8 6,
    ret 8 (.inst 7)]) [u8 7] (u8 7) 1,
  blocks "copy.block.result" (copyFn #[⟨4, tCU8, .block #[⟨5, tNoret, .br 4 (.inst 3)⟩]⟩, load 6 tU8 4,
    ret 7 (.inst 6)]) [u8 7] (u8 7) 1,
  blocks "copy.block.item" (copyFn #[⟨4, tCU8, .elemPtr (.inst 3) (cIdx 0)⟩, load 5 tU8 4,
    ret 6 (.inst 5)]) [u8 7] (u8 7) 1,
  blocks "copy.block.return" (copyFn #[ret 4 (.inst 3)]) [u8 7] (.ptr ⟨some 0, 0⟩) 1,
  stuckOn "copy.atomic" (copyFn #[⟨4, tU8, .atomicLoad (.inst 3) .seqCst⟩, ret 5 (.inst 4)]) [u8 7],
  stuckOn "copy.volatile" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (.inst 0),
    ⟨3, tVU8, .bitcast false (.inst 1)⟩, load 4 tU8 3, ret 5 (.inst 4)]) [u8 7],
  -- The value is of the pointee type, read at that type, and only after its store.
  stuckOn "copy.load.type" (copyFn #[load 4 tI8 3, ret 5 (.inst 4)]) [u8 7],
  stuckOn "copy.store.type" (cfn #[tI8] #[⟨1, tPU8, .alloc⟩, store 2 1 (.inst 0),
    ⟨3, tCU8, .bitcast false (.inst 1)⟩, load 4 tU8 3, ret 5 (.inst 4)]) [i8 7],
  stuckOn "copy.read.before" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩, ⟨3, tCU8, .bitcast false (.inst 1)⟩, load 4 tU8 3,
    store 2 1 (.inst 0), ret 5 (.inst 4)]) [u8 7],
  -- A store in a nested body gives the copy no value after that body.
  stuckOn "copy.nested.store" (cfn #[tU8] #[⟨1, tPU8, .alloc⟩,
    ⟨2, tVoid, .block #[store 3 1 (.inst 0), ⟨4, tNoret, .br 2 .void⟩]⟩,
    ⟨5, tCU8, .bitcast false (.inst 1)⟩, load 6 tU8 5, ret 7 (.inst 6)]) [u8 7],
  -- The copy holds the value from the time of its store, not what its place holds later.
  copyOfPlace #[load 6 tU8 4, ret 7 (.inst 6)] ⟨"copy.place", pure .void, .val (u8 7)⟩,
  copyOfPlace #[load 6 tU8 0, ret 7 (.inst 6)] ⟨"copy.place.after", pure .void, .val (u8 9)⟩,
  -- In a loop, that of its own iteration: `y = x.*; const p = &y; x.* = y + 1; if (p.* == 8) return x.*`.
  -- `if (x.* != y + 1) return 0` before it ends the loop where a store is lost (the mutant `store-dropped`).
  ⟨"copy.loop", do
    let p ← Zig.allocStack 1 1
    Zig.store 1 p (7 : BitVec 8)
    exec (cfn #[tPU8] #[⟨1, tNoret, .loop #[load 2 tU8 0, ⟨3, tPU8, .alloc⟩, store 4 3 (.inst 2),
      ⟨5, tCU8, .bitcast false (.inst 3)⟩, ⟨6, tU8, .arith .add .wrap (.inst 2) (cU8 1)⟩, store 7 0 (.inst 6),
      load 14 tU8 0, ⟨15, tBool, .cmp .eq (.inst 14) (.inst 6)⟩,
      ⟨16, tNoret, .condBr (.inst 15) #[load 8 tU8 5, ⟨9, tBool, .cmp .eq (.inst 8) (cU8 8)⟩,
          ⟨10, tNoret, .condBr (.inst 9) #[load 11 tU8 0, ret 12 (.inst 11)] #[⟨13, tNoret, .«repeat» 1⟩]⟩]
        #[ret 17 (cU8 0)]⟩]⟩])
      [.ptr p], .val (u8 9)⟩]

/-! ## Aggregates: structs, tuples and arrays as values, and their bytes -/

def pair (x y : Nat) : Value := .ofList [u8 x, u32 y]
def cPair (x y : Int) : Val := .agg tP #[.int tU8 x, .int tU32 y]
/-- An `N { p: P { 7, 9 }, on: true }`. -/
def nest : Value := .ofList [pair 7 9, .bool true]
def two (a b : Value) : Value := .ofList [a, b]

/-- A function of one parameter of type `t` with a local of the pointer type `pt` that is a
block: instruction 2 is the local's address. -/
def aggLocal (t pt : TyId) (rest : Array Inst) : Func :=
  fn #[t] (#[⟨1, pt, .alloc⟩, ⟨2, pt, .bitcast false (.inst 1)⟩] ++ rest)

/-- `aggLocal` of a `P`, with `x := 7` and (`both`) `y := 9` stored through field pointers. -/
def byFields (both : Bool) (rest : Array Inst) : Func :=
  aggLocal tU8 tPP (#[⟨3, tPU8, .fieldPtr (.inst 2) 0⟩, ⟨4, tPU32, .fieldPtr (.inst 2) 1⟩,
    store 5 3 (cU8 7)] ++ (if both then #[store 6 4 (.int tU32 9)] else #[]) ++ rest)

/-- Store the argument in a local of its type and load it again. -/
def roundTrip (t pt : TyId) : Func :=
  aggLocal t pt #[store 3 2 (.inst 0), load 4 t 2, ret 5 (.inst 4)]

/-- `S7 { v: u7 }` stored whole, then its one byte read as a `u8`. -/
def paddedByte (d : Dialect) : Func :=
  { aggLocal tS7 tPS7 #[store 3 2 (.inst 0), ⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4,
      ret 6 (.inst 5)] with dialect := d }

def llvm (v : ZigVersion) : Dialect := { Dialect.ofVersion v with backend := Target.llvmBackend }

/-- The byte of a stored `bool`, read as a `u8`: `store i1` up to Zig 0.16 defines bit 0 only. -/
def boolByte (d : Dialect) : Func :=
  { fn #[tBool] #[⟨1, tPBool, .alloc⟩, ⟨2, tPBool, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0),
      ⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4, ret 6 (.inst 5)] with dialect := d }

def s7 : Value := .ofList [.int false 7 127]

def aggChecks : List Check := [
  good "agg.field.x" (un tP tU8 (.structFieldVal · 0)) [pair 7 9] (u8 7),
  good "agg.field.y" (un tP tU32 (.structFieldVal · 1)) [pair 7 9] (u32 9),
  good "agg.field.nested" (fn #[tN] #[⟨1, tP, .structFieldVal (.inst 0) 0⟩,
    ⟨2, tU32, .structFieldVal (.inst 1) 1⟩, ret 3 (.inst 2)]) [nest] (u32 9),
  good "agg.field.tuple" (un tTup tBool (.structFieldVal · 1)) [two (u8 7) (.bool true)] (.bool true),
  stuckOn "agg.field.index" (un tP tU8 (.structFieldVal · 2)) [pair 7 9],
  -- An array has items, not fields; a struct has fields, not items.
  stuckOn "agg.field.array" (un tArr2 tU8 (.structFieldVal · 0)) [two (u8 1) (u8 2)],
  stuckOn "agg.item.struct" (un tP tU8 (.arrayElemVal · (cIdx 0))) [pair 7 9],
  good "agg.init.struct" (fn #[tU8, tU32] #[⟨2, tP, .aggregateInit #[.inst 0, .inst 1]⟩, ret 3 (.inst 2)])
    [u8 7, u32 9] (pair 7 9),
  good "agg.init.array" (fn #[tU8, tU8] #[⟨2, tArr2, .aggregateInit #[.inst 0, .inst 1]⟩,
    ret 3 (.inst 2)]) [u8 3, u8 4] (two (u8 3) (u8 4)),
  -- `[2:5]u8`: the instruction has the two items, the sentinel's exported value comes last.
  good "agg.init.sentinel.value" (fn #[tU8, tU8] #[⟨2, tArrZv, .aggregateInit #[.inst 0, .inst 1]⟩,
    ret 3 (.inst 2)]) [u8 3, u8 4] (.ofList [u8 3, u8 4, u8 5]),
  -- `[2:0]u8` without the sentinel's value in the export has no meaning here; nor has an
  -- instruction with the sentinel as an operand.
  stuckOn "agg.init.sentinel" (fn #[tU8, tU8] #[⟨2, tArrZ, .aggregateInit #[.inst 0, .inst 1]⟩,
    ret 3 (.inst 2)]) [u8 3, u8 4],
  stuckOn "agg.init.sentinel.items" (fn #[tU8, tU8] #[⟨2, tArrZ,
    .aggregateInit #[.inst 0, .inst 1, cU8 0]⟩, ret 3 (.inst 2)]) [u8 3, u8 4],
  stuckOn "agg.init.sentinel.value.items" (fn #[tU8, tU8] #[⟨2, tArrZv,
    .aggregateInit #[.inst 0, .inst 1, cU8 5]⟩, ret 3 (.inst 2)]) [u8 3, u8 4],
  stuckOn "agg.init.count" (fn #[tU8] #[⟨1, tP, .aggregateInit #[.inst 0]⟩, ret 2 (.inst 1)]) [u8 7],
  good "agg.init.packed" (fn #[tU8] #[⟨1, tK, .aggregateInit #[.inst 0]⟩, ret 2 (.inst 1)]) [u8 7]
    (.ofList [u8 7]),
  good "agg.item.first" (un tArr2 tU8 (.arrayElemVal · (cIdx 0))) [two (u8 3) (u8 4)] (u8 3),
  good "agg.item.last" (un tArr2 tU8 (.arrayElemVal · (cIdx 1))) [two (u8 3) (u8 4)] (u8 4),
  bad "agg.item.bounds" (un tArr2 tU8 (.arrayElemVal · (cIdx 2))) [two (u8 3) (u8 4)] .illegal,
  good "agg.item.sentinel" (un tArrZ tU8 (.arrayElemVal · (cIdx 2))) [.ofList [u8 3, u8 4, u8 0]] (u8 0),
  bad "agg.item.sentinel.bounds" (un tArrZ tU8 (.arrayElemVal · (cIdx 3))) [.ofList [u8 3, u8 4, u8 0]]
    .illegal,
  good "agg.const" (fn #[] #[ret 0 (cPair 7 9)]) [] (pair 7 9),
  good "agg.const.nested" (fn #[] #[ret 0 (.agg tN #[cPair 7 9, .bool true])]) [] nest,
  good "agg.const.field" (fn #[] #[⟨0, tU32, .structFieldVal (cPair 7 9) 1⟩, ret 1 (.inst 0)]) [] (u32 9),
  good "agg.const.sentinel" (fn #[] #[ret 0 (.agg tArrZ #[cU8 3, cU8 4, cU8 0])]) []
    (.ofList [u8 3, u8 4, u8 0]),
  stuckOn "agg.const.count" (fn #[] #[ret 0 (.agg tP #[cU8 7])]) [],
  stuckOn "agg.const.sentinel.count" (fn #[] #[ret 0 (.agg tArrZ #[cU8 3, cU8 4])]) [],
  stuckOn "agg.const.undef" (fn #[] #[ret 0 (.agg tP #[cU8 7, .undef tU32])]) [],
  good "agg.arg.nested" (fn #[tN] #[ret 1 (.inst 0)]) [nest] nest,
  stuckOn "agg.arg.type" (fn #[tP] #[ret 1 (cU8 0)]) [two (u8 7) (u8 9)],
  stuckOn "agg.arg.count" (fn #[tP] #[ret 1 (cU8 0)]) [.ofList [u8 7]],
  stuckOn "agg.arg.item.type" (fn #[tArr2] #[ret 1 (cU8 0)]) [two (u8 7) (.bool true)],
  -- An argument type of four levels (`[1]N`): the value is checked at every level.
  good "agg.arg.depth" (fn #[tArrN] #[⟨1, tN, .arrayElemVal (.inst 0) (cIdx 0)⟩, ret 2 (.inst 1)])
    [.ofList [nest]] nest,
  stuckOn "agg.arg.depth.type" (fn #[tArrN] #[ret 1 (cU8 0)])
    [.ofList [.ofList [.ofList [u8 7, u8 9], .bool true]]],
  -- A struct stored whole: each field at the exporter's offset (`y` first).
  good "mem.agg.store.x" (aggLocal tP tPP #[store 3 2 (.inst 0), ⟨4, tPU8, .fieldPtr (.inst 2) 0⟩,
    load 5 tU8 4, ret 6 (.inst 5)]) [pair 7 9] (u8 7),
  good "mem.agg.store.y" (aggLocal tP tPP #[store 3 2 (.inst 0), ⟨4, tPU32, .fieldPtr (.inst 2) 1⟩,
    load 5 tU32 4, ret 6 (.inst 5)]) [pair 7 9] (u32 9),
  good "mem.agg.load" (byFields true #[load 7 tP 2, ret 8 (.inst 7)]) [u8 0] (pair 7 9),
  -- A struct with an undefined field is loaded whole as an unspecified value (`Zig.load`).
  bad "mem.agg.load.undefined" (byFields false #[load 7 tP 2, ret 8 (.inst 7)]) [u8 0] .unspecified,
  -- The store of a whole struct makes its padding undefined (the byte after `x`).
  bad "mem.agg.padding" (aggLocal tP tPP #[⟨3, tPU8, .fieldPtr (.inst 2) 0⟩,
    ⟨4, tMany, .bitcast false (.inst 3)⟩, ⟨5, tMany, .ptrAdd false (.inst 4) (cIdx 1)⟩,
    store 6 5 (cU8 5), store 7 2 (.inst 0), load 8 tU8 5, ret 9 (.inst 8)]) [pair 7 9] .unspecified,
  good "mem.agg.padding.kept" (aggLocal tP tPP #[⟨3, tPU8, .fieldPtr (.inst 2) 0⟩,
    ⟨4, tMany, .bitcast false (.inst 3)⟩, ⟨5, tMany, .ptrAdd false (.inst 4) (cIdx 1)⟩,
    store 6 2 (.inst 0), store 7 5 (cU8 5), load 8 tU8 5, ret 9 (.inst 8)]) [pair 7 9] (u8 5),
  bad "mem.agg.store.undef" (aggLocal tP tPP #[store 3 2 (.inst 0), store 4 2 (.undef tP),
    ⟨5, tPU8, .fieldPtr (.inst 2) 0⟩, load 6 tU8 5, ret 7 (.inst 6)]) [pair 7 9] .unspecified,
  good "mem.agg.const" (aggLocal tU8 tPP #[store 3 2 (cPair 7 9), load 4 tP 2, ret 5 (.inst 4)]) [u8 0]
    (pair 7 9),
  good "mem.agg.nested" (roundTrip tN tPN) [nest] nest,
  good "mem.agg.nested.field" (aggLocal tN tPN #[store 3 2 (.inst 0), ⟨4, tPBool, .fieldPtr (.inst 2) 1⟩,
    load 5 tBool 4, ret 6 (.inst 5)]) [nest] (.bool true),
  good "mem.bool.byte.extended" (boolByte (llvm .v0_17_1)) [.bool true] (u8 1),
  bad "mem.bool.byte.loose" (boolByte (llvm .v0_16_0)) [.bool true] .unspecified,
  good "mem.agg.tuple" (roundTrip tTup tPTup) [two (u8 7) (.bool true)] (two (u8 7) (.bool true)),
  good "mem.agg.array" (roundTrip tArrP tPArrP) [two (pair 1 2) (pair 3 4)] (two (pair 1 2) (pair 3 4)),
  good "mem.agg.array.item" (aggLocal tArrP tPArrP #[store 3 2 (.inst 0),
    ⟨4, tPP, .elemPtr (.inst 2) (cIdx 1)⟩, load 5 tP 4, ret 6 (.inst 5)]) [two (pair 1 2) (pair 3 4)]
    (pair 3 4),
  good "mem.agg.elem.val" (aggLocal tArrP tPArrP #[store 3 2 (.inst 0),
    ⟨4, tP, .ptrElemVal (.inst 2) (cIdx 1)⟩, ret 5 (.inst 4)]) [two (pair 1 2) (pair 3 4)] (pair 3 4),
  good "mem.agg.array.sentinel" (roundTrip tArrZ tPArrZ) [.ofList [u8 3, u8 4, u8 0]]
    (.ofList [u8 3, u8 4, u8 0]),
  -- A register local holds an aggregate as it holds any value.
  good "mem.agg.cell" (fn #[tP] #[⟨1, tPP, .alloc⟩, store 2 1 (.inst 0), load 3 tP 1, ret 4 (.inst 3)])
    [pair 7 9] (pair 7 9),
  stuckOn "mem.agg.cell.type" (fn #[tP] #[⟨1, tPP, .alloc⟩, store 2 1 (.bool true), load 3 tP 1,
    ret 4 (.inst 3)]) [pair 7 9],
  -- A field read, an aggregate of values and an aggregate constant leave a local in its cell, where
  -- a `bool` is no `u8`; an aggregate that holds the local's address puts it in a block.
  stuckOn "mem.cell.field.read" (beside (.structFieldVal (.inst 0) 0) tU8) [pair 7 9],
  stuckOn "mem.cell.agg.init" (beside (.aggregateInit #[cU8 1, .int tU32 2]) tP) [pair 7 9],
  stuckOn "mem.cell.agg.const" (beside (.structFieldVal (cPair 7 9) 0) tU8) [pair 7 9],
  bad "mem.cell.agg.address" (beside (.aggregateInit #[cU8 1, .inst 1]) tP) [pair 7 9] .unspecified,
  -- A value that is not of its instruction's type (`{ u8, u8 }` at `P`) has no bytes.
  stuckOn "mem.agg.store.type" (aggLocal tU8 tPP #[⟨3, tP, .aggregateInit #[.inst 0, .inst 0]⟩,
    store 4 2 (.inst 3), ret 5 (cU8 0)]) [u8 7],
  good "mem.opt.some" (roundTrip tOpt tPOpt) [.optSome (u8 7)] (.optSome (u8 7)),
  good "mem.opt.none" (roundTrip tOpt tPOpt) [.optNone] .optNone,
  bad "mem.opt.undefined" (aggLocal tOpt tPOpt #[load 3 tOpt 2, ret 4 (.inst 3)]) [.optNone] .unspecified,
  -- `?u8` is its payload, then the flag byte.
  good "mem.opt.flag" (aggLocal tOpt tPOpt #[store 3 2 (.inst 0), ⟨4, tMany, .bitcast false (.inst 2)⟩,
    ⟨5, tU8, .ptrElemVal (.inst 4) (cIdx 1)⟩, ret 6 (.inst 5)]) [.optSome (u8 7)] (u8 1),
  good "mem.opt.payload" (aggLocal tOpt tPOpt #[store 3 2 (.inst 0), ⟨4, tPU8, .bitcast false (.inst 2)⟩,
    load 5 tU8 4, ret 6 (.inst 5)]) [.optSome (u8 7)] (u8 7),
  onBytes "mem.slice.store" tSlice whole #[⟨1, tPSlice, .alloc⟩, ⟨2, tPSlice, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), load 4 tSlice 2, ⟨5, tU8, .sliceElemVal (.inst 4) (cIdx 2)⟩, ret 6 (.inst 5)]
    (.val (u8 30)),
  -- An integer with a padding bit inside a struct: stored extended by LLVM from 0.17 (the byte is
  -- defined), with an undefined padding bit before, and without a rule for an unknown backend.
  good "mem.agg.int.extended" (paddedByte (llvm .v0_17_1)) [s7] (u8 127),
  bad "mem.agg.int.loose" (paddedByte (llvm .v0_16_0)) [s7] .unspecified,
  stuckOn "mem.agg.int.unknown" (paddedByte (.ofVersion .v0_17_1)) [s7],
  -- At a big-endian target the fields have the target's byte order: the first byte of `P { 7, 9 }` is the
  -- highest of `y`.
  good "mem.agg.bigendian" { aggLocal tP tPP #[store 3 2 (.inst 0), ⟨4, tPU8, .bitcast false (.inst 2)⟩,
    load 5 tU8 4, ret 6 (.inst 5)] with dialect := { llvm .v0_17_1 with endian := .big } } [pair 7 9] (u8 0)]

/-! ## `ret_load`: the result through the return pointer -/

def retLoad (id : InstId) (p : InstId) : Inst := ⟨id, tNoret, .retLoad (.inst p)⟩

def u0 : Value := .int false 0 0

/-- `return .{ .x = 7, .y = 9 }` as Sema emits it: the fields stored through field pointers of the
return pointer, then `ret_load`. `both`: `y` is stored too. `block`: the return pointer is cast, so it is
a block and no register local. -/
def retFields (both : Bool) (block : Bool := true) : Func :=
  let s : InstId := if block then 6 else 0
  fn #[] (#[⟨0, tPP, .alloc⟩] ++ (if block then #[⟨6, tPP, .bitcast false (.inst 0)⟩] else #[]) ++
    #[⟨1, tPU8, .fieldPtr (.inst s) 0⟩, store 2 1 (cU8 7), ⟨3, tPU32, .fieldPtr (.inst s) 1⟩] ++
    (if both then #[store 4 3 (.int tU32 9)] else #[]) ++ #[retLoad 5 s])

/-- A local set field by field, as Sema emits it: no store goes to a field without bits. `deep = false`: of the
type `Z { a: u8, z: void }`, with `a := 7`; else of `D { p: Z, e: E, t: struct { void, u0 }, b: u8 }`, with
`p.a := 7` and, if `all`, `b := 9`. Then the whole local by a `load` or, if `out`, by `ret_load`. `block`: as in
`retFields`. `packed`: the type of `z` is a `packed struct {}`. -/
def unitFields (deep block out : Bool) (all : Bool := true) (packed : Bool := false) : Func :=
  let z := types.size
  let s : InstId := if block then 1 else 0
  let (t, p) := if deep then (z + 2, z + 3) else (z, z + 1)
  { fn #[] (#[⟨0, p, .alloc⟩] ++ (if block then #[⟨1, p, .bitcast false (.inst 0)⟩] else #[]) ++
      (if deep then #[⟨2, z + 1, .fieldPtr (.inst s) 0⟩, ⟨3, tPU8, .fieldPtr (.inst 2) 0⟩]
        else #[⟨3, tPU8, .fieldPtr (.inst s) 0⟩]) ++ #[store 4 3 (cU8 7)] ++
      (if deep && all then #[⟨5, tPU8, .fieldPtr (.inst s) 3⟩, store 6 5 (cU8 9)] else #[]) ++
      if out then #[retLoad 7 s] else #[load 7 t s, ret 8 (.inst 7)]) with
    ret := t
    types := types ++ #[.struct "Z" "auto" #[("a", tU8), ("z", if packed then z + 4 else tVoid)], .ptr "one" false z,
      .struct "D" "auto" #[("p", z), ("e", tE), ("t", tTupZ), ("b", tU8)], .ptr "one" false (z + 2),
      .struct "Z0" "packed" #[]]
    layouts := layouts ++ #[{ size := some 1, align := some 1, offsets := #[0, 1] }, ptrLayout 1,
      { size := some 2, align := some 1, offsets := #[0, 2, 2, 1] }, ptrLayout 1, unitLayout] }

/-- The register local and the block give the same value: a part without bits has the one value of its type. A
`packed struct {}` has none in `unitVal?`: the local is stuck there, and not `.unspecified`. -/
def unitFieldChecks : List Check :=
  [false, true].flatMap fun out => [false, true].flatMap fun block =>
    let name (s : String) := s!"unit.{s}.{if out then "ret" else "load"}.{if block then "block" else "cell"}"
    [good (name "field") (unitFields false block out) [] (two (u8 7) .void),
     good (name "deep") (unitFields true block out) []
       (.ofList [two (u8 7) .void, .aggNil, two .void u0, u8 9]),
     bad (name "unset") (unitFields true block out (all := false)) [] .unspecified,
     if block then good (name "packed") (unitFields false block out (packed := true)) [] (two (u8 7) .aggNil)
     else stuckOn (name "packed") (unitFields false block out (packed := true)) []]

def retLoadChecks : List Check := unitFieldChecks ++ [
  -- A return pointer that only `store` and `ret_load` use is a register local.
  good "ret.load.cell" (cellLocal #[store 2 1 (.inst 0), retLoad 3 1]) [u8 7] (u8 7),
  bad "ret.load.cell.undefined" (cellLocal #[retLoad 2 1]) [u8 7] .unspecified,
  bad "ret.load.cell.store.undef" (cellLocal #[store 2 1 (.inst 0), store 3 1 (.undef tU8),
    retLoad 4 1]) [u8 7] .unspecified,
  stuckOn "ret.load.cell.type" (cellLocal #[store 2 1 (.bool true), retLoad 3 1]) [u8 7],
  good "ret.load.cell.agg" (fn #[tP] #[⟨1, tPP, .alloc⟩, store 2 1 (.inst 0), retLoad 3 1])
    [pair 7 9] (pair 7 9),
  -- One whose address is taken is a block, read before the frame ends.
  good "ret.load.block" (blockLocal #[store 3 2 (.inst 0), retLoad 4 2]) [u8 7] (u8 7),
  bad "ret.load.block.undefined" (blockLocal #[retLoad 3 2]) [u8 7] .unspecified,
  good "ret.load.fields" (retFields true) [] (pair 7 9),
  bad "ret.load.fields.undefined" (retFields false) [] .unspecified,
  good "ret.load.path" (retFields true (block := false)) [] (pair 7 9),
  bad "ret.load.path.undefined" (retFields false (block := false)) [] .unspecified,
  -- The loaded type is the pointee of the operand's type: the low byte of a `u32` through a `*u8`.
  good "ret.load.pointee" (fn #[tU32] #[⟨1, tPU32, .alloc⟩, ⟨2, tPU8, .bitcast false (.inst 1)⟩,
    store 3 1 (.inst 0), retLoad 4 2]) [u32 16909060] (u8 4),
  -- It leaves the function from inside a block, and nothing after it runs.
  good "ret.load.exit" (cellLocal #[store 2 1 (.inst 0), ⟨3, tU8, .block #[retLoad 4 1]⟩,
    ret 5 (cU8 9)]) [u8 7] (u8 7),
  -- A backend returns a result without bits without a load (the return pointer of
  -- `fn f() struct {} { return .{}; }` is never stored to): the type's one value, from an undefined
  -- local, an undefined block and a pointer that no block backs.
  good "ret.load.bitless.cell" (fn #[] #[⟨0, tPE, .alloc⟩, retLoad 1 0]) [] .aggNil,
  good "ret.load.bitless.block" (fn #[] #[⟨0, tPE, .alloc⟩, ⟨1, tPE, .bitcast false (.inst 0)⟩,
    retLoad 2 1]) [] .aggNil,
  good "ret.load.bitless.null" (fn #[tPVoid] #[retLoad 1 0]) [.ptr Zig.Ptr.null] .void,
  good "ret.load.bitless.int" (fn #[] #[⟨0, tPU0, .alloc⟩, retLoad 1 0]) [] u0,
  good "ret.load.bitless.enum" (fn #[] #[⟨0, tPOne, .alloc⟩, retLoad 1 0]) [] u0,
  good "ret.load.bitless.array" (fn #[] #[⟨0, tPArrU0, .alloc⟩, retLoad 1 0]) [] (two u0 u0),
  good "ret.load.bitless.tuple" (fn #[] #[⟨0, tPTupZ, .alloc⟩, retLoad 1 0]) [] (two .void u0),
  -- An exhaustive enum without a field has no value.
  stuckOn "ret.load.bitless.none" (fn #[] #[⟨0, tPNone, .alloc⟩, retLoad 1 0]) [],
  -- Nor has a pointee whose size the export does not give.
  stuckOn "ret.load.layout" { cellLocal #[store 2 1 (.inst 0), retLoad 3 1] with
    layouts := layouts.set! tU8 {} } [u8 7],
  stuckOn "ret.load.operand" (fn #[tU8] #[retLoad 1 0]) [u8 7]]

/-! ## Integers with padding bits in memory (`intEnc`, the dialect's rule) -/

/-- A local of the padded integer type `t` (pointer type `pt`) that is a block: the argument
stored, then its one byte read as a `u8`. -/
def paddedStore (d : Dialect) (t pt : TyId) (v : Val := .inst 0) : Func :=
  { fn #[t] #[⟨1, pt, .alloc⟩, ⟨2, tPU8, .bitcast false (.inst 1)⟩, store 3 1 v, load 4 tU8 2,
      ret 5 (.inst 4)] with dialect := d }

/-- A `u8` local that is a block: the argument stored, then read as the padded integer type `t`
(pointer type `pt`). -/
def paddedLoad (d : Dialect) (t : TyId := tU7) (pt : TyId := tPU7) : Func :=
  { fn #[tU8] #[⟨1, tPU8, .alloc⟩, ⟨2, pt, .bitcast false (.inst 1)⟩, store 3 1 (.inst 0),
      load 4 t 2, ret 5 (.inst 4)] with dialect := d }

def u7 (n : Nat) : Value := .int false 7 (BitVec.ofNat 7 n)

def i7 (n : Int) : Value := .int true 7 (BitVec.ofInt 7 n)

/-- A big-endian target. -/
def big : Dialect := { llvm .v0_17_1 with endian := .big }

/-- Every function above has the dialect of `fn`, whose backend is unknown: an integer without
padding bits has its bytes at every backend. The padded ones follow the backend's rule. -/
def paddedChecks : List Check := [
  -- The first byte of an integer of two bytes, at both byte orders.
  good "mem.int.little" (paddedStore (llvm .v0_17_1) tU16 tPU16) [.int false 16 0x1234] (u8 0x34),
  good "mem.int.big" (paddedStore big tU16 tPU16) [.int false 16 0x1234] (u8 0x12),
  good "mem.int.padded.big" (paddedStore big tU12 tPU12) [.int false 12 0x234] (u8 0x02),
  -- LLVM from Zig 0.17.0 stores the whole byte, zero- or sign-extended.
  good "mem.int.padded.store.extended" (paddedStore (llvm .v0_17_1) tU7 tPU7) [u7 127] (u8 127),
  good "mem.int.padded.store.signed" (paddedStore (llvm .v0_17_1) tI7 tPI7) [i7 (-1)] (u8 255),
  -- Before, the padding bit of a stored integer is unspecified.
  bad "mem.int.padded.store.loose" (paddedStore (llvm .v0_16_0) tU7 tPU7) [u7 127] .unspecified,
  stuckOn "mem.int.padded.store.unknown" (paddedStore (.ofVersion .v0_17_1) tU7 tPU7) [u7 127],
  stuckOn "mem.int.padded.store.undef.unknown" (paddedStore (.ofVersion .v0_17_1) tU7 tPU7 (.undef tU7))
    [u7 127],
  -- A load at the extended rule needs the padding to be the extension of the value bits.
  bad "mem.int.padded.load.extended" (paddedLoad (llvm .v0_17_1)) [u8 255] .unspecified,
  good "mem.int.padded.load.extended.value" (paddedLoad (llvm .v0_17_1)) [u8 127] (u7 127),
  good "mem.int.padded.load.signed" (paddedLoad (llvm .v0_17_1) tI7 tPI7) [u8 255] (i7 (-1)),
  bad "mem.int.padded.load.signed.padding" (paddedLoad (llvm .v0_17_1) tI7 tPI7) [u8 127] .unspecified,
  -- Before, a load reads the value bits and rejects a set bit above them: the sign bit of an
  -- `i7` is a value bit, and the byte 127 is -1.
  good "mem.int.padded.load.loose" (paddedLoad (llvm .v0_16_0) tI7 tPI7) [u8 127] (i7 (-1)),
  bad "mem.int.padded.load.loose.set" (paddedLoad (llvm .v0_16_0)) [u8 255] .unspecified,
  stuckOn "mem.int.padded.load.unknown" (paddedLoad (.ofVersion .v0_17_1)) [u8 255]]

/-! ## Enums: a value is its tag, a `Value.int` of the tag type -/

def cL (n : Int) : Val := .enumTag tL n
def cPr (n : Int) : Val := .enumTag tPr n
def cC (n : Int) : Val := .enumTag tC n

/-- `switch (l) { .green => 20, .red, .yellow => 10 }` as Sema emits it for an exhaustive enum: an
`else` body that panics (`corruptSwitch`). -/
def enumSwitch : Func :=
  fn #[tL] #[⟨1, tNoret, .switchBr (.inst 0) #[
      ⟨#[cL 2], #[], #[ret 2 (cU8 20)]⟩, ⟨#[cL 0, cL 1], #[], #[ret 3 (cU8 10)]⟩]
    #[⟨4, tNoret, .call (.func "debug.FullPanic((function 'defaultPanic')).corruptSwitch" true none) #[]⟩,
      ⟨5, tNoret, .unreach⟩]⟩]

/-- `switch (c) { .ok => 0, .warn => 1, _ => 2 }` of the non-exhaustive `C`. -/
def codeSwitch : Func :=
  fn #[tC] #[⟨1, tNoret, .switchBr (.inst 0) #[
      ⟨#[cC 0], #[], #[ret 2 (cU8 0)]⟩, ⟨#[cC 1], #[], #[ret 3 (cU8 1)]⟩] #[ret 4 (cU8 2)]⟩]

/-- A local of the enum type `t` (pointer type `pt`) that is a block: the `u8` argument stored
through a `*u8` view of it, then the local loaded as `t`. -/
def enumBytes (t pt : TyId) : Func :=
  fn #[tU8] #[⟨1, pt, .alloc⟩, ⟨2, tPU8, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0),
    load 4 t 1, ret 5 (.inst 4)]

/-- `C7`'s value `m` (`-1`) stored in a block, then its one byte read as a `u8`. -/
def paddedTag (d : Dialect) : Func :=
  { fn #[] #[⟨0, tPC7, .alloc⟩, ⟨1, tPU8, .bitcast false (.inst 0)⟩, store 2 0 (.enumTag tC7 (-1)),
      load 3 tU8 1, ret 4 (.inst 3)] with dialect := d }

def enumChecks : List Check := [
  -- An argument: a value of the tag type, named if the enum is exhaustive.
  good "enum.arg" (fn #[tL] #[ret 1 (.inst 0)]) [u8 2] (u8 2),
  stuckOn "enum.arg.unnamed" (fn #[tL] #[ret 1 (.inst 0)]) [u8 3],
  good "enum.arg.signed" (fn #[tPr] #[ret 1 (.inst 0)]) [i8 (-1)] (i8 (-1)),
  stuckOn "enum.arg.tag.type" (fn #[tPr] #[ret 1 (.inst 0)]) [u8 255],
  good "enum.arg.open" (fn #[tC] #[ret 1 (.inst 0)]) [u8 200] (u8 200),
  -- A constant: its tag at the tag type.
  good "enum.const" (fn #[] #[ret 0 (cPr (-1))]) [] (i8 (-1)),
  good "enum.const.opt" (fn #[] #[ret 0 (.optSome tOptL (cL 1))]) [] (.optSome (u8 1)),
  good "enum.const.agg" (fn #[] #[ret 0 (.agg tArrL #[cL 2, cL 0])]) [] (.ofList [u8 2, u8 0]),
  -- `==` and `!=` compare the tags.
  good "enum.cmp.eq" (bin tL tBool (.cmp .eq)) [u8 1, u8 1] (.bool true),
  good "enum.cmp.eq.differ" (bin tL tBool (.cmp .eq)) [u8 1, u8 2] (.bool false),
  good "enum.cmp.ne" (bin tL tBool (.cmp .ne)) [u8 1, u8 2] (.bool true),
  good "enum.cmp.const" (fn #[tPr] #[⟨1, tBool, .cmp .eq (.inst 0) (cPr 5)⟩, ret 2 (.inst 1)])
    [i8 5] (.bool true),
  good "enum.cmp.const.differ" (fn #[tPr] #[⟨1, tBool, .cmp .eq (.inst 0) (cPr 5)⟩, ret 2 (.inst 1)])
    [i8 (-1)] (.bool false),
  -- `switch_br` on the tag.
  good "enum.switch.case" enumSwitch [u8 2] (u8 20),
  good "enum.switch.items" enumSwitch [u8 1] (u8 10),
  good "enum.switch.open.named" codeSwitch [u8 1] (u8 1),
  good "enum.switch.open.else" codeSwitch [u8 77] (u8 2),
  -- `@enumFromInt` (`intcast`): the integer's value must be a tag; a checked cast panics
  -- (`invalidEnumValue`), an unchecked one is illegal.
  good "enum.from.int" (un tU8 tL (.intCast true)) [u8 2] (u8 2),
  bad "enum.from.int.unnamed" (un tU8 tL (.intCast true)) [u8 3] .panic,
  bad "enum.from.int.unsafe" (un tU8 tL (.intCast false)) [u8 3] .illegal,
  good "enum.from.int.signed" (un tI8 tPr (.intCast true)) [i8 (-1)] (i8 (-1)),
  -- The source's value, not its bits: `255` is no tag of `Pr` (`low` is `-1`).
  bad "enum.from.int.value" (un tU8 tPr (.intCast true)) [u8 255] .panic,
  good "enum.from.int.open" (un tU32 tC (.intCast true)) [u32 200] (u8 200),
  bad "enum.from.int.open.range" (un tU32 tC (.intCast true)) [u32 300] .panic,
  -- `@intFromEnum` and other casts of the tag.
  good "enum.to.int" (un tPr tI8 (.intCast true)) [i8 (-1)] (i8 (-1)),
  bad "enum.to.int.range" (un tPr tU8 (.intCast true)) [i8 (-1)] .overflow,
  good "enum.to.int.widen" (un tL tU32 (.intCast true)) [u8 2] (u32 2),
  good "enum.to.enum" (un tL tC (.intCast true)) [u8 2] (u8 2),
  -- `@bitCast`: the bits, read with the result's signedness; an enum result checks its tag.
  good "enum.bitcast.to.int" (un tPr tU8 (.bitcast false)) [i8 (-1)] (u8 255),
  good "enum.bitcast.from.int" (un tU8 tPr (.bitcast true)) [u8 255] (i8 (-1)),
  bad "enum.bitcast.unnamed" (un tU8 tPr (.bitcast true)) [u8 1] .panic,
  bad "enum.bitcast.unnamed.unsafe" (un tU8 tPr (.bitcast false)) [u8 1] .illegal,
  good "enum.bitcast.open" (un tU8 tC (.bitcast false)) [u8 77] (u8 77),
  stuckOn "enum.bitcast.width" (un tU32 tC (.bitcast false)) [u32 1],
  -- `is_named_enum_value`.
  good "enum.named" (un tC tBool .isNamedEnum) [u8 1] (.bool true),
  good "enum.named.not" (un tC tBool .isNamedEnum) [u8 77] (.bool false),
  good "enum.named.exhaustive" (un tPr tBool .isNamedEnum) [i8 5] (.bool true),
  stuckOn "enum.named.int" (un tU8 tBool .isNamedEnum) [u8 1],
  -- Memory: the bytes of the tag; bytes without a name are no value of an exhaustive enum.
  good "enum.mem" (roundTrip tL tPL) [u8 2] (u8 2),
  good "enum.mem.signed" (roundTrip tPr tPPr) [i8 (-1)] (i8 (-1)),
  good "enum.mem.bytes" (enumBytes tL tPL) [u8 1] (u8 1),
  bad "enum.mem.unnamed" (enumBytes tL tPL) [u8 3] .illegal,
  good "enum.mem.bytes.signed" (enumBytes tPr tPPr) [u8 255] (i8 (-1)),
  good "enum.mem.opt" (roundTrip tOptL tPOptL) [.optSome (u8 2)] (.optSome (u8 2)),
  bad "enum.mem.undefined" (fn #[] #[⟨0, tPL, .alloc⟩, ⟨1, tPL, .bitcast false (.inst 0)⟩,
    load 2 tL 1, ret 3 (.inst 2)]) [] .unspecified,
  -- A register local holds the value.
  good "enum.cell" (fn #[tL] #[⟨1, tPL, .alloc⟩, store 2 1 (.inst 0), load 3 tL 1, ret 4 (.inst 3)])
    [u8 2] (u8 2),
  -- A tag with a padding bit is stored by the dialect's rule (`intEnc`).
  good "enum.mem.padded.extended" (paddedTag (llvm .v0_17_1)) [] (u8 255),
  bad "enum.mem.padded.loose" (paddedTag (llvm .v0_16_0)) [] .unspecified,
  stuckOn "enum.mem.padded.unknown" (paddedTag (fn #[] #[]).dialect) []]

/-! ## Control flow -/

/-- `switch (x) { 1 => 10, 2, 3 => 20, 5...7 => 30, else => 40 }`. -/
def switch : Func :=
  fn #[tU8] #[⟨1, tNoret, .switchBr (.inst 0) #[
      ⟨#[cU8 1], #[], #[ret 2 (cU8 10)]⟩, ⟨#[cU8 2, cU8 3], #[], #[ret 3 (cU8 20)]⟩,
      ⟨#[], #[(cU8 5, cU8 7)], #[ret 4 (cU8 30)]⟩] #[ret 5 (cU8 40)]⟩]

/-- `switch (x) { a => 1, b => 2, else => 3 }` on a parameter of the type `t`, in the function that
`mk` makes. -/
def switchOn (t : TyId) (a b : Val) (mk : Array TyId → Array Inst → Func := fn) : Func :=
  mk #[t] #[⟨1, tNoret, .switchBr (.inst 0) #[⟨#[a], #[], #[ret 2 (cU8 1)]⟩, ⟨#[b], #[], #[ret 3 (cU8 2)]⟩]
    #[ret 4 (cU8 3)]⟩]

/-- `switchOn` of a pointer to byte `k` of `withBytes`, of the items `a` and `b`. -/
def switchPtr (name : String) (k : Nat) (a b : Val) (want : Nat) : Check :=
  ⟨name, withBytes fun p => exec (switchOn tPU8 a b) [.ptr (p.elem 1 (BitVec.ofNat 64 k))], .val (u8 want)⟩

/-- `if (seen) return 99; seen = true;` then `rest`: `seen` is the register local `cell`, and the
instructions are `id` … `id + 3`. It ends a run that enters the case again. -/
def once (id cell : InstId) (rest : Array Inst) : Array Inst :=
  #[load id tBool cell, ⟨id + 1, tNoret, .condBr (.inst id) #[ret (id + 2) (cU8 99)]
    (#[store (id + 3) cell (.bool true)] ++ rest)⟩]

/-- A register local `seen = false` (`id`, `id + 1`). -/
def unseen (id : InstId) : Array Inst := #[⟨id, tPBool, .alloc⟩, store (id + 1) id (.bool false)]

def dispatch (id target : InstId) (v : Val) : Inst := ⟨id, tNoret, .switchDispatch target v⟩

/-- `sw: switch (x) { a => continue :sw b, b => 10, else => 40 }` on a parameter of the type `t`, in the
function that `mk` makes. -/
def labeled (t : TyId) (a b : Val) (mk : Array TyId → Array Inst → Func := fn) : Func :=
  mk #[t] (unseen 10 ++ #[⟨1, tNoret, .loopSwitchBr (.inst 0)
    #[⟨#[a], #[], once 20 10 #[dispatch 2 1 b]⟩, ⟨#[b], #[], #[ret 3 (cU8 10)]⟩] #[ret 4 (cU8 40)]⟩])

/-- `sum = 0; sw: switch (n) { 0 => return sum, else => |v| { sum += v; continue :sw v - 1 } }`, the
sum and the selector's copy register locals (as Sema copies a captured selector). -/
def dispatchSum : Func :=
  fn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (cU8 0), ⟨3, tPU8, .alloc⟩, store 4 3 (.inst 0),
    ⟨5, tNoret, .loopSwitchBr (.inst 0) #[⟨#[cU8 0], #[], #[load 6 tU8 1, ret 7 (.inst 6)]⟩]
      #[load 8 tU8 3, load 9 tU8 1, ⟨10, tU8, .arith .add .checked (.inst 9) (.inst 8)⟩, store 11 1 (.inst 10),
        ⟨12, tU8, .arith .sub .checked (.inst 8) (cU8 1)⟩, store 13 3 (.inst 12), dispatch 14 5 (.inst 12)]⟩]

/-- `dispatchSum` with a pointer parameter: the function uses memory, so its switch pays steps. -/
def dispatchSumMem : Func := { dispatchSum with params := #[tU8, tMany] }

/-- Two labeled switches, one in a case of the other:
`a: switch (x) { 0 => b: switch (y) { 0 => continue :a 5, 1 => continue :b 0, else => 3 }, 5 => 50, else => 9 }`. -/
def dispatchNested : Func :=
  fn #[tU8, tU8] (unseen 10 ++ unseen 12 ++ #[⟨2, tNoret, .loopSwitchBr (.inst 0)
    #[⟨#[cU8 0], #[], #[⟨3, tNoret, .loopSwitchBr (.inst 1)
        #[⟨#[cU8 0], #[], once 20 10 #[dispatch 4 2 (cU8 5)]⟩, ⟨#[cU8 1], #[], once 30 12 #[dispatch 5 3 (cU8 0)]⟩]
        #[ret 6 (cU8 3)]⟩]⟩,
      ⟨#[cU8 5], #[], #[ret 7 (cU8 50)]⟩] #[ret 8 (cU8 9)]⟩])

/-- `i = 0; while (true) { sw: switch (i) { n => return i + 100, else => { i += 1; continue; } } }`: a
`continue` of the loop around a labeled switch, whose next entry starts at the new `i`. -/
def dispatchInLoop : Func :=
  fn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (cU8 0), ⟨3, tNoret, .loop #[load 4 tU8 1,
    ⟨5, tNoret, .loopSwitchBr (.inst 4)
      #[⟨#[cU8 3], #[], #[⟨6, tU8, .arith .add .checked (.inst 4) (cU8 100)⟩, ret 7 (.inst 6)]⟩]
      #[⟨8, tU8, .arith .add .checked (.inst 4) (cU8 1)⟩, store 9 1 (.inst 8), ⟨10, tNoret, .«repeat» 3⟩]⟩]⟩]

/-- `i = 0; while (i < n) i += 1; return i`, the counter a register local. -/
def count : Func :=
  fn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (cU8 0), ⟨3, tNoret, .loop #[
    load 4 tU8 1, ⟨5, tBool, .cmp .lt (.inst 4) (.inst 0)⟩,
    ⟨6, tNoret, .condBr (.inst 5)
      #[⟨7, tU8, .arith .add .checked (.inst 4) (cU8 1)⟩, store 8 1 (.inst 7), ⟨9, tNoret, .«repeat» 3⟩]
      #[ret 10 (.inst 4)]⟩]⟩]

/-- `count` with a pointer parameter: the function uses memory, so its loop pays steps. -/
def countMem : Func := { count with params := #[tU8, tMany] }

/-- The steps a run of `f` in the program of `f` alone pays (`Mem.ticks`). -/
def ticks (f : Func) (args : List Value) : Zig.MemM Value := do
  let before := (← get).ticks
  let _ ← exec f args { funcs := #[f] }
  pure (u64 ((← get).ticks - before))

/-- `f(again, p) = if (again) f(again, p) else 7`: recursive, and it uses memory (`p`). -/
def recursive : Func :=
  fn #[tBool, tMany] #[⟨2, tNoret, .condBr (.inst 0)
    #[⟨3, tU8, .call (.func "arms.f" false none) #[.inst 0, .inst 1]⟩, ret 4 (.inst 3)]
    #[ret 5 (cU8 7)]⟩]

/-- `f` run in the program of `f` alone, the running thread's stack budget set to `S` first. -/
def budgeted (S : Nat) (f : Func) (args : List Value) : Zig.MemM Value := do
  modify fun m => { m with stacks := #[{ budget := some S }] }
  exec f args { funcs := #[f] }

/-- A block local in one branch of a conditional. -/
def branchBlock : Func :=
  fn #[tBool] #[⟨1, tNoret, .condBr (.inst 0)
    #[⟨2, tPU8, .alloc⟩, ⟨3, tPU8, .bitcast false (.inst 2)⟩, store 4 3 (cU8 7), load 5 tU8 3, ret 6 (.inst 5)]
    #[ret 7 (cU8 2)]⟩]

/-- `count` with a block local in its loop, which each iteration stores to and loads from. -/
def loopBlock : Func :=
  fn #[tU8] #[⟨1, tPU8, .alloc⟩, store 2 1 (cU8 0), ⟨3, tNoret, .loop #[load 4 tU8 1,
    ⟨11, tPU8, .alloc⟩, ⟨12, tPU8, .bitcast false (.inst 11)⟩, store 13 12 (.inst 4), load 14 tU8 12,
    ⟨5, tBool, .cmp .lt (.inst 14) (.inst 0)⟩,
    ⟨6, tNoret, .condBr (.inst 5)
      #[⟨7, tU8, .arith .add .checked (.inst 4) (cU8 1)⟩, store 8 1 (.inst 7), ⟨9, tNoret, .«repeat» 3⟩]
      #[ret 10 (.inst 14)]⟩]⟩]

/-- The stack depth that a run of `recursive` (base case) leaves behind under the budget `S`. -/
def frameLeft (S : Nat) : Zig.MemM Value := do
  let _ ← budgeted S recursive [.bool false, .ptr Zig.Ptr.null]
  pure (u64 ((← get).stackDepth (← get).current))

def tryFn : Func :=
  fn #[tEU] #[⟨1, tU8, .«try» (.inst 0) #[ret 2 (cU8 99)]⟩, ret 3 (.inst 1)]

def panicCall (member : String) : Func :=
  fn #[] #[⟨0, tNoret, .call (.func member true none) #[]⟩, ⟨1, tNoret, .unreach⟩]

def fullPanic (member : String) : String := "debug.FullPanic((function 'defaultPanic'))." ++ member

def flowChecks : List Check := [
  good "flow.arg.second" (fn #[tU8, tU8] #[ret 2 (.inst 1)]) [u8 3, u8 4] (u8 4),
  good "flow.block" (fn #[] #[⟨0, tU8, .block #[⟨1, tNoret, .br 0 (cU8 7)⟩]⟩, ret 2 (.inst 0)]) [] (u8 7),
  -- A `br` of the outer block from inside an inner one skips the rest of both.
  good "flow.block.outer" (fn #[] #[⟨0, tU8, .block #[
    ⟨1, tU8, .block #[⟨2, tNoret, .br 0 (cU8 5)⟩]⟩, ⟨3, tNoret, .br 0 (cU8 9)⟩]⟩, ret 4 (.inst 0)]) [] (u8 5),
  good "flow.cond.then" (fn #[tBool] #[⟨1, tNoret, .condBr (.inst 0) #[ret 2 (cU8 1)] #[ret 3 (cU8 2)]⟩])
    [.bool true] (u8 1),
  good "flow.cond.else" (fn #[tBool] #[⟨1, tNoret, .condBr (.inst 0) #[ret 2 (cU8 1)] #[ret 3 (cU8 2)]⟩])
    [.bool false] (u8 2),
  good "flow.switch.item" switch [u8 1] (u8 10),
  good "flow.switch.item.second" switch [u8 3] (u8 20),
  good "flow.switch.range.low" switch [u8 5] (u8 30),
  good "flow.switch.range.high" switch [u8 7] (u8 30),
  good "flow.switch.else" switch [u8 4] (u8 40),
  good "flow.switch.else.above" switch [u8 8] (u8 40),
  -- A range of a signed operand is compared signed: `-1` lies in `-2...2`.
  good "flow.switch.range.signed" (fn #[tI8] #[⟨1, tNoret, .switchBr (.inst 0)
    #[⟨#[], #[(.int tI8 (-2), .int tI8 2)], #[ret 2 (cU8 30)]⟩] #[ret 3 (cU8 40)]⟩]) [i8 (-1)] (u8 30),
  -- A `bool` and an error (by its name).
  good "flow.switch.bool.true" (switchOn tBool (.bool true) (.bool false)) [.bool true] (u8 1),
  good "flow.switch.bool.false" (switchOn tBool (.bool true) (.bool false)) [.bool false] (u8 2),
  good "flow.switch.error.first" (switchOn tSet (.err tSet "A") (.err tSet "B")) [.errName "A"] (u8 1),
  good "flow.switch.error.second" (switchOn tSet (.err tSet "A") (.err tSet "B")) [.errName "B"] (u8 2),
  good "flow.switch.error.else" (switchOn tAny (.err tSet "A") (.err tSet "B")) [.errName "C"] (u8 3),
  -- A pointer by its address: the bytes of `withBytes` are at 4096 …, and an item without a block is one.
  switchPtr "flow.switch.ptr.first" 0 (.ptrInt tPU8 4096) (.ptrInt tPU8 4097) 1,
  switchPtr "flow.switch.ptr.second" 1 (.ptrInt tPU8 4096) (.ptrInt tPU8 4097) 2,
  switchPtr "flow.switch.ptr.else" 2 (.ptrInt tPU8 4096) (.ptrInt tPU8 4097) 3,
  -- An item of another kind than the selector, a range of a `bool`, and a selector that Zig does not have.
  stuckOn "flow.switch.item.kind" (switchOn tBool (cU8 1) (cU8 0)) [.bool true],
  stuckOn "flow.switch.range.bool" (fn #[tBool] #[⟨1, tNoret, .switchBr (.inst 0)
    #[⟨#[], #[(.bool false, .bool true)], #[ret 2 (cU8 1)]⟩] #[ret 3 (cU8 2)]⟩]) [.bool true],
  stuckOn "flow.switch.optional" (switchOn tOpt (.optNull tOpt) (.optNull tOpt)) [.optNone],
  -- A labeled switch: a dispatch runs the case of the new selector, of every kind of selector.
  good "flow.dispatch.int" (labeled tU8 (cU8 7) (cU8 9)) [u8 7] (u8 10),
  good "flow.dispatch.none" (labeled tU8 (cU8 7) (cU8 9)) [u8 9] (u8 10),
  good "flow.dispatch.else" (labeled tU8 (cU8 7) (cU8 9)) [u8 8] (u8 40),
  good "flow.dispatch.enum" (labeled tL (cL 0) (cL 2)) [u8 0] (u8 10),
  good "flow.dispatch.bool" (labeled tBool (.bool true) (.bool false)) [.bool true] (u8 10),
  good "flow.dispatch.error" (labeled tSet (.err tSet "A") (.err tSet "B")) [.errName "A"] (u8 10),
  ⟨"flow.dispatch.ptr", withBytes fun p => exec (labeled tPU8 (.ptrInt tPU8 4096) (.ptrInt tPU8 4097)) [.ptr p],
    .val (u8 10)⟩,
  good "flow.dispatch.sum" dispatchSum [u8 4] (u8 10),
  good "flow.dispatch.nested" dispatchNested [u8 0, u8 1] (u8 50),
  good "flow.dispatch.outer" dispatchNested [u8 0, u8 0] (u8 50),
  good "flow.dispatch.nested.else" dispatchNested [u8 0, u8 7] (u8 3),
  good "flow.dispatch.in.loop" dispatchInLoop [u8 0] (u8 103),
  -- A labeled switch left by a `br` of an enclosing block.
  good "flow.dispatch.break" (fn #[tU8] (unseen 10 ++ #[⟨1, tU8, .block #[⟨2, tNoret, .loopSwitchBr (.inst 0)
    #[⟨#[cU8 1], #[], #[⟨3, tNoret, .br 1 (cU8 7)⟩]⟩] (once 20 10 #[dispatch 4 2 (cU8 1)])⟩]⟩, ret 5 (.inst 1)]))
    [u8 0] (u8 7),
  -- One step per round of the switch of a function that uses memory, the last one included.
  ⟨"flow.dispatch.ticks", withBytes fun p => ticks dispatchSumMem [u8 4, .ptr p], .val (u64 5)⟩,
  ⟨"flow.dispatch.ticks.pure", ticks dispatchSum [u8 4], .val (u64 0)⟩,
  stuckOn "flow.dispatch.unbound" (fn #[tU8] #[dispatch 1 9 (.inst 0)]) [u8 0],
  good "flow.loop" count [u8 5] (u8 5),
  good "flow.loop.zero" count [u8 0] (u8 0),
  -- A loop left by a `br` of an enclosing block.
  good "flow.loop.break" (fn #[] #[⟨0, tU8, .block #[⟨1, tNoret, .loop #[⟨2, tNoret, .br 0 (cU8 7)⟩]⟩]⟩,
    ret 3 (.inst 0)]) [] (u8 7),
  -- One step per run of the loop body of a function that uses memory, the last one included.
  ⟨"flow.loop.ticks", withBytes fun p => ticks countMem [u8 5, .ptr p], .val (u64 6)⟩,
  ⟨"flow.loop.ticks.pure", ticks count [u8 5], .val (u64 0)⟩,
  -- A recursive function that uses memory pays one step at its entry.
  ⟨"flow.entry.tick", withBytes fun p => ticks recursive [.bool false, .ptr p], .val (u64 1)⟩,
  ⟨"flow.entry.tick.pure", ticks count [u8 0], .val (u64 0)⟩,
  -- It also charges its frame (`Zig.frameBase`, 16 bytes) to the stack budget at its entry,
  -- before its body, and releases it at its return (`Program.framed`, STK-01).
  ⟨"flow.entry.frame.overflow", budgeted 8 recursive [.bool false, .ptr Zig.Ptr.null],
    .err .stackOverflow⟩,
  ⟨"flow.entry.frame.fits", budgeted 16 recursive [.bool false, .ptr Zig.Ptr.null], .val (u8 7)⟩,
  ⟨"flow.entry.frame.released", frameLeft 16, .val (u64 0)⟩,
  -- A function without recursion charges no frame.
  ⟨"flow.entry.frame.nonrecursive", budgeted 0 countMem [u8 2, .ptr Zig.Ptr.null], .val (u8 2)⟩,
  -- The stack blocks are allocated at the entry: one in a branch that does not run is charged too,
  -- and one in a loop is charged once (`Sem.slotsOf`).
  good "flow.entry.block.nested" branchBlock [.bool true] (u8 7),
  ⟨"flow.entry.block.charged", budgeted 1 branchBlock [.bool false], .err .stackOverflow⟩,
  ⟨"flow.entry.block.fits", budgeted 2 branchBlock [.bool false], .val (u8 2)⟩,
  ⟨"flow.entry.block.loop", budgeted 2 loopBlock [u8 3], .val (u8 3)⟩,
  bad "flow.unreachable" (fn #[] #[⟨0, tNoret, .unreach⟩]) [] .illegal,
  bad "flow.trap" (fn #[] #[⟨0, tNoret, .trap⟩]) [] .panic,
  good "flow.try.payload" tryFn [.errOk (u8 7)] (u8 7),
  good "flow.try.error" tryFn [.errErr "A"] (u8 99),
  good "flow.debug" (fn #[] #[⟨0, tVoid, .line 3⟩, ⟨1, tVoid, .dbg none none⟩, ret 2 (cU8 7)]) [] (u8 7),
  stuckOn "flow.fall.off" (fn #[] #[⟨0, tVoid, .line 3⟩]) [],
  stuckOn "flow.br.unbound" (fn #[] #[⟨0, tNoret, .br 9 (cU8 7)⟩]) []]

def callChecks : List Check := [
  good "call.args" (fn #[tU8, tU8] #[⟨2, tU8, .call (.func "arms.pair" false none) #[.inst 0, .inst 1]⟩,
    ret 3 (.inst 2)]) [u8 3, u8 4] (u8 52),
  bad "call.panic.default" (panicCall "debug.defaultPanic") [] .panic,
  bad "call.panic.overflow" (panicCall (fullPanic "integerOverflow")) [] .overflow,
  bad "call.panic.bounds" (panicCall (fullPanic "outOfBounds")) [] .outOfBounds,
  bad "call.panic.start" (panicCall (fullPanic "startGreaterThanEnd")) [] .outOfBounds,
  bad "call.panic.zero" (panicCall (fullPanic "divideByZero")) [] .divByZero,
  bad "call.panic.unreachable" (panicCall (fullPanic "reachedUnreachable")) [] .unreachable,
  bad "call.panic.null" (panicCall (fullPanic "unwrapNull")) [] .panic,
  stuckOn "call.unknown" (panicCall "arms.none") [],
  stuckOn "call.arg.type" (fn #[tU8] #[ret 1 (.inst 0)]) [.bool true],
  stuckOn "call.arg.signedness" (fn #[tU8] #[ret 1 (.inst 0)]) [i8 1],
  stuckOn "call.arg.count" (fn #[tU8] #[ret 1 (.inst 0)]) [u8 1, u8 2],
  stuckOn "call.arg.error.unknown" (fn #[tEU] #[ret 1 (cU8 0)]) [.errErr "Z"]]

/-! ## Pointers and addresses

The first block of the empty memory is at address 4096 (the fresh placement), so the four bytes of
`withBytes` are at 4096 … 4099. -/

/-- A function of a 32-bit target (`usize` is `u32`). -/
def fn32 (params : Array TyId) (body : Array Inst) : Func :=
  { fn params body with dialect := { Dialect.ofVersion .v0_17_1 with ptrBytes := 4 } }

/-- `f(n) = (@ptrFromInt(n) : rt).*`, read as a `u8`. -/
def loadAt (rt : TyId) : Func :=
  fn #[tU64] #[⟨1, rt, .bitcast false (.inst 0)⟩, ⟨2, tU8, .load (.inst 1)⟩, ret 3 (.inst 2)]

/-- `f(p) = @intFromPtr(p)` on a 32-bit target. -/
def addr32 : Func := fn32 #[tMany] #[⟨1, tU32, .bitcast false (.inst 0)⟩, ret 2 (.inst 1)]

def addrChecks : List Check := [
  -- `@intFromPtr`: the address of the block plus the offset.
  ⟨"addr.of.ptr", withBytes fun p => exec (un tMany tU64 (.bitcast false)) [.ptr (p.elem 1 2)],
    .val (u64 4098)⟩,
  good "addr.of.ptr.noblock" (un tMany tU64 (.bitcast false)) [.ptr ⟨none, 77⟩] (u64 77),
  bad "addr.of.ptr.dangling" (un tMany tU64 (.bitcast false)) [.ptr ⟨some 3, 0⟩] .illegal,
  -- On a 32-bit target `usize` is `u32`, and an address past its range has no value.
  good "addr.of.ptr.w32" addr32 [.ptr ⟨none, 77⟩] (u32 77),
  bad "addr.of.ptr.w32.wide" addr32 [.ptr ⟨none, 4294967301⟩] .unspecified,
  stuckOn "addr.of.ptr.width" (un tMany tU32 (.bitcast false)) [.ptr ⟨none, 77⟩],
  -- `@ptrFromInt`: the pointer into the block that covers the address, after the checks.
  ⟨"addr.to.ptr", withBytes fun _ => exec (loadAt tMany) [u64 4097], .val (u8 20)⟩,
  ⟨"addr.round.trip", withBytes fun p => exec (fn #[tMany] #[⟨1, tU64, .bitcast false (.inst 0)⟩,
      ⟨2, tMany, .bitcast false (.inst 1)⟩, ⟨3, tU8, .load (.inst 2)⟩, ret 4 (.inst 3)])
      [.ptr (p.elem 1 3)], .val (u8 40)⟩,
  good "addr.to.ptr.noblock" (un tU64 tPU32 (.bitcast false)) [u64 8] (.ptr ⟨none, 8⟩),
  bad "addr.to.ptr.null" (un tU64 tMany (.bitcast false)) [u64 0] .illegal,
  bad "addr.to.ptr.misaligned" (un tU64 tPU32 (.bitcast false)) [u64 4097] .illegal,
  bad "addr.to.ptr.noblock.load" (loadAt tMany) [u64 4097] .illegal,
  stuckOn "addr.to.ptr.width" (un tU32 tMany (.bitcast false)) [u32 8],
  -- A `bitcast` of an integer constant to a pointer is Sema's placeholder: no meaning.
  stuckOn "addr.to.ptr.const" { fn #[] #[⟨0, tMany, .bitcast false (cIdx 8)⟩, ret 1 (.inst 0)] with
    ret := tMany } [],
  -- `@alignCast` checks the address against a stricter alignment, and no other pointer cast does.
  ⟨"addr.align.cast", withBytes fun p => exec (un tMany tPU32 (.bitcast false)) [.ptr p],
    .val (.ptr ⟨some 0, 0⟩)⟩,
  ⟨"addr.align.cast.misaligned", withBytes fun p => exec (un tMany tPU32 (.bitcast false))
    [.ptr (p.elem 1 2)], .err .illegal⟩,
  -- To an alignment of 2, at an odd offset: no check, so a check of the result's alignment fails.
  ⟨"addr.align.cast.looser", withBytes fun p =>
    exec { un tPU32 tMany (.bitcast false) with layouts := layouts.set! tMany (ptrLayout 2) }
    [.ptr (p.elem 1 1)], .val (.ptr ⟨some 0, 1⟩)⟩,
  -- The bytes of an integer read as a pointer have no pointer value (decision R1, `Enc Ptr`),
  -- even where they are a valid address (`punned`): a conservative `.illegal`.
  ⟨"addr.int.bytes.as.ptr", (do
      let pp ← Zig.allocStack 8 8
      Zig.store 8 pp (4096 : BitVec 64)
      exec (fn #[tPPU8] #[⟨1, tPU8, .load (.inst 0)⟩, ret 2 (.inst 1)]) [.ptr pp]), .err .illegal⟩,
  -- A cast to a pointer type whose alignment the export does not give asserts an unknown one.
  ⟨"addr.align.cast.unknown", withBytes fun p => exec
    { un tMany tPU8 (.bitcast false) with layouts := layouts.set! tPU8 { size := some 8, align := some 8 } }
    [.ptr p], .stuck⟩]

/-! ## Packed structs and bit-pointers

The packed types follow the shared table (ids from `types.size`): `Q = packed struct { a: u3,
b: bool, c: u4 }` (one byte, `a` in the low bits), `R = packed struct { e: M, r: u6 }` with the
exhaustive `M = enum(u2) { x, y, z }`, `F = packed struct { x: f32 }`, `W = packed struct { a: u4, b: u4, w: u8 }` (a whole-byte field) and the
bit-pointers `*align(1:4:1) u4` and `*align(1:3:1) bool` into a `Q`, and the nested
`N1 = packed struct { r: R }`, `N2 = packed struct { n: N1 }`, the 6-bit `P6 = packed struct
{ lo: u3, hi: u3 }`, `S3 = packed struct { a: i3, b: u5 }` (a signed field),
`I = packed struct { a: u4, b: u8 }` and `O = packed struct { lo: u4, mid: I }` (16 bits, `mid` at
bit 4, `mid.b` at bit 8) with the bit-pointers `*align(1:4:2) I` and `*align(1:8:2) u8`, and the
bit-pointers `*align(1:3:1) u4` (`BpBad`, a wrong offset), `*align(1:4:1) u4` without
`vector_index` (`BpLane`), `*align(1:6:1) u3` (`BpOver`) and `*align(1:0:1) u3` (`BpU3`). -/

def pk (k : Nat) : TyId := types.size + k
def pkU3 : TyId := pk 0
def pkU4 : TyId := pk 1
def pkQ : TyId := pk 2
def pkPQ : TyId := pk 3
def pkBpU4 : TyId := pk 4
def pkBpB : TyId := pk 5
def pkU2 : TyId := pk 6
def pkM : TyId := pk 7
def pkU6 : TyId := pk 8
def pkR : TyId := pk 9
def pkF32 : TyId := pk 10
def pkF : TyId := pk 11
def pkBpBad : TyId := pk 12
def pkPBp : TyId := pk 13
def pkW : TyId := pk 14
def pkPW : TyId := pk 15
def pkBpLane : TyId := pk 16
def pkN1 : TyId := pk 17
def pkN2 : TyId := pk 18
def pkP6 : TyId := pk 19
def pkPP6 : TyId := pk 20
def pkBpOver : TyId := pk 21
def pkI3 : TyId := pk 22
def pkS3 : TyId := pk 23
def pkU5 : TyId := pk 24
def pkI : TyId := pk 25
def pkO : TyId := pk 26
def pkPO : TyId := pk 27
def pkBpI : TyId := pk 28
def pkBpIb : TyId := pk 29
def pkBpU3 : TyId := pk 30

def pkTypes : Array Ty := #[
  .int false 3, .int false 4, .struct "Q" "packed" #[("a", pkU3), ("b", tBool), ("c", pkU4)],
  .ptr "one" false pkQ, .ptr "one" false pkU4, .ptr "one" false tBool, .int false 2,
  .enum "M" pkU2 true #[("x", 0), ("y", 1), ("z", 2)], .int false 6,
  .struct "R" "packed" #[("e", pkM), ("r", pkU6)], .float 32, .struct "F" "packed" #[("x", pkF32)],
  .ptr "one" false pkU4, .ptr "one" false pkBpU4,
  .struct "W" "packed" #[("a", pkU4), ("b", pkU4), ("w", tU8)], .ptr "one" false pkW,
  .ptr "one" false pkU4, .struct "N1" "packed" #[("r", pkR)], .struct "N2" "packed" #[("n", pkN1)],
  .struct "P6" "packed" #[("lo", pkU3), ("hi", pkU3)], .ptr "one" false pkP6, .ptr "one" false pkU3,
  .int true 3, .struct "S3" "packed" #[("a", pkI3), ("b", pkU5)], .int false 5,
  .struct "I" "packed" #[("a", pkU4), ("b", tU8)], .struct "O" "packed" #[("lo", pkU4), ("mid", pkI)],
  .ptr "one" false pkO, .ptr "one" false pkI, .ptr "one" false tU8, .ptr "one" false pkU3]

/-- A bit-pointer `*align(1:off:host)` of an export that says it is no vector lane pointer. -/
def bitPtrLayout (host off : Nat) : Layout :=
  { ptrLayout 1 with hostSize := host, bitOffset := off, vectorIndexExported := true }

def pkLayouts : Array Layout := #[
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, ptrLayout 1, bitPtrLayout 1 4, bitPtrLayout 1 3,
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 },
  { size := some 4, align := some 4 }, { size := some 4, align := some 4 }, bitPtrLayout 1 3,
  ptrLayout 8, { size := some 2, align := some 2 }, ptrLayout 2,
  { bitPtrLayout 1 4 with vectorIndexExported := false }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 }, ptrLayout 1,
  bitPtrLayout 1 6, { size := some 1, align := some 1 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, { size := some 2, align := some 2 },
  { size := some 2, align := some 2 }, ptrLayout 1, bitPtrLayout 2 4, bitPtrLayout 2 8,
  bitPtrLayout 1 0]

def pfn (params : Array TyId) (body : Array Inst) : Func :=
  { fn params body with types := types ++ pkTypes, layouts := layouts ++ pkLayouts }

def pun (pt rt : TyId) (op : Val → Op) : Func := pfn #[pt] #[⟨1, rt, op (.inst 0)⟩, ret 2 (.inst 1)]

def pbin (pt rt : TyId) (op : Val → Val → Op) : Func :=
  pfn #[pt, pt] #[⟨2, rt, op (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]

def pkInt (w n : Nat) : Value := .int false w (BitVec.ofNat w n)

/-- A `Q { a, b, c }`. -/
def pkq (a : Nat) (b : Bool) (c : Nat) : Value := .ofList [pkInt 3 a, .bool b, pkInt 4 c]

/-- A `P6 { lo, hi }`. -/
def p6 (lo hi : Nat) : Value := .ofList [pkInt 3 lo, pkInt 3 hi]

/-- Store the `P6` argument in a stack local and load it back (at the shared table's dialect,
whose backend is not recorded: its padding rule is unknown). -/
def p6RoundTrip : Func := pfn #[pkP6] #[⟨1, pkPP6, .alloc⟩, ⟨2, pkPP6, .bitcast false (.inst 1)⟩,
  store 3 2 (.inst 0), load 4 pkP6 2, ret 5 (.inst 4)]

/-- A function of a pointer parameter of type `pt`, run on byte 3 of `withBytes` (40: as a `Q`,
`a = 0`, `b = true`, `c = 2`). -/
def onQ (name : String) (pt : TyId) (body : Array Inst) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => exec (pfn #[pt] body) [.ptr (p.elem 1 3)], want⟩

/-- A local 1 of the type `Q` that holds the parameter 0, the pointers 3, 4 and 5 to its fields, then `rest`. -/
def packedLocal (rest : Array Inst) (r : TyId := pkQ) : Func :=
  { pfn #[pkQ] (#[⟨1, pkPQ, .alloc⟩, store 2 1 (.inst 0), ⟨3, pkBpU3, .fieldPtr (.inst 1) 0⟩, ⟨4, pkBpB, .fieldPtr (.inst 1) 1⟩,
    ⟨5, pkBpU4, .fieldPtr (.inst 1) 2⟩] ++ rest) with ret := r }

/-- `packedLocal` with `Q` in three bytes, a host that a big-endian target accesses as four, at the dialect `d`. -/
def host3 (d : Dialect) : Func :=
  let f := packedLocal #[]
  let bits (t off : Nat) (ls : Array Layout) : Array Layout := ls.set! t (bitPtrLayout 3 off)
  { f with dialect := d, layouts := bits pkBpU3 0 (bits pkBpB 3 (bits pkBpU4 4 (f.layouts.set! pkQ { size := some 3, align := some 1 }))) }

/-- A `packed` struct that is set and read field by field is a register local; its fields are the values that its bits
in a block give. -/
def packedLocalChecks : List Check :=
  let rest : Array Inst := #[store 6 5 (.int pkU4 3), store 7 4 (.bool true), load 8 pkQ 1, ret 9 (.inst 8)]
  let blocksOf (name : String) (f : Func) (n : Nat) : Check :=
    ⟨name, do let v ← exec f [pkq 5 false 10]; pure (.ofList [v, u64 (← get).blocks.size]),
      .val (.ofList [pkq 5 true 3, u64 n])⟩
  -- The same function as a block: the address is cast to an integer.
  [blocksOf "reg.packed" (packedLocal rest) 0,
  blocksOf "reg.packed.block" (packedLocal (#[⟨10, tU64, .bitcast false (.inst 1)⟩] ++ rest)) 1,
  inRegs "packed" (packedLocal rest) true,
  -- A bit-pointer that is passed on, one to other bits, and one whose host the target accesses as a longer integer.
  -- `undefined` stored to a field or to the whole struct: the memory has its bytes.
  inRegs "packed.undef.field" (packedLocal (#[store 10 5 (.undef pkU4)] ++ rest)) false,
  inRegs "packed.undef" (packedLocal (#[store 10 1 (.undef pkQ)] ++ rest)) false,
  inRegs "packed.passed" (packedLocal #[⟨6, tVoid, .call (.func "arms.pair" false none) #[.inst 5]⟩]) false,
  inRegs "packed.offset" (packedLocal #[⟨6, pkBpBad, .fieldPtr (.inst 1) 2⟩]) false,
  inRegs "packed.type" (packedLocal #[⟨6, pkBpU3, .fieldPtr (.inst 1) 2⟩]) false,
  inRegs "packed.host" (host3 (llvm .v0_17_1)) true, inRegs "packed.padded" (host3 big) false]

def packedChecks : List Check := packedLocalChecks ++ [
  -- `@bitCast` through the bits, field 0 lowest: 165 = 0b1010_0101.
  good "packed.bitcast.from.int" (pun tU8 pkQ (.bitcast false)) [u8 165] (pkq 5 false 10),
  good "packed.bitcast.to.int" (pun pkQ tU8 (.bitcast false)) [pkq 5 false 10] (u8 165),
  good "packed.bitcast.enum" (pun tU8 pkR (.bitcast false)) [u8 6] (.ofList [pkInt 2 2, pkInt 6 1]),
  -- Bits of an exhaustive enum field that are no named tag: illegal behaviour.
  bad "packed.bitcast.enum.unnamed" (pun tU8 pkR (.bitcast false)) [u8 3] .illegal,
  stuckOn "packed.bitcast.width" (pun tU32 pkQ (.bitcast false)) [u32 165],
  good "packed.field" (pun pkQ pkU4 (.structFieldVal · 2)) [pkq 5 false 10] (pkInt 4 10),
  good "packed.init" (pfn #[pkU3, tBool, pkU4] #[⟨3, pkQ, .aggregateInit #[.inst 0, .inst 1, .inst 2]⟩,
    ret 4 (.inst 3)]) [pkInt 3 5, .bool false, pkInt 4 10] (pkq 5 false 10),
  -- A constant is the value of its backing integer.
  good "packed.const" (pfn #[] #[ret 0 (.int pkQ 165)]) [] (pkq 5 false 10),
  good "packed.const.float" (pfn #[] #[ret 0 (.int pkF 0x3F800000)]) [] (.ofList [.float .f32 ⟨0x3F800000#32⟩]),
  good "packed.init.float" (pfn #[] #[⟨0, pkF, .aggregateInit #[.float pkF32 0x3F800000]⟩, ret 1 (.inst 0)]) []
    (.ofList [.float .f32 ⟨0x3F800000#32⟩]),
  good "packed.cmp.eq" (pbin pkQ tBool (.cmp .eq)) [pkq 5 false 10, pkq 5 false 10] (.bool true),
  good "packed.cmp.ne" (pbin pkQ tBool (.cmp .ne)) [pkq 5 false 10, pkq 5 true 10] (.bool true),
  good "packed.cmp.eq.differ" (pbin pkQ tBool (.cmp .eq)) [pkq 5 false 10, pkq 5 true 10] (.bool false),
  stuckOn "packed.cmp.lt" (pbin pkQ tBool (.cmp .lt)) [pkq 5 false 10, pkq 5 true 10],
  -- A `switch` on a packed struct compares the bits, labeled or not.
  good "packed.switch" (switchOn pkQ (.int pkQ 166) (.int pkQ 165) pfn) [pkq 5 false 10] (u8 2),
  good "packed.switch.else" (switchOn pkQ (.int pkQ 166) (.int pkQ 165) pfn) [pkq 5 true 10] (u8 3),
  good "packed.dispatch" (labeled pkQ (.int pkQ 165) (.int pkQ 166) pfn) [pkq 5 false 10] (u8 10),
  stuckOn "packed.arg.type" (pfn #[pkQ] #[ret 1 (.inst 0)]) [.ofList [u8 5, .bool false, pkInt 4 10]],
  -- An argument of nested packed structs with an enum three levels down (`N2 { N1 { R } }`):
  -- checked against its dictionary at any nesting, not against `argsOk`'s fuel.
  good "packed.arg.nested" (pfn #[pkN2] #[ret 1 (.inst 0)])
    [.ofList [.ofList [.ofList [pkInt 2 2, pkInt 6 1]]]] (.ofList [.ofList [.ofList [pkInt 2 2, pkInt 6 1]]]),
  -- In memory a packed struct is its backing integer's bytes.
  good "packed.mem.round.trip" (pfn #[pkQ] #[⟨1, pkPQ, .alloc⟩, ⟨2, pkPQ, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), load 4 pkQ 2, ret 5 (.inst 4)]) [pkq 5 false 10] (pkq 5 false 10),
  -- A 6-bit packed struct in memory: a backing integer with padding bits has a dictionary only
  -- where the dialect's padding rule is known (`packedEncOf`, as `intEnc`).
  good "packed.mem.padded" { p6RoundTrip with dialect := llvm .v0_17_1 } [p6 5 2] (p6 5 2),
  stuckOn "packed.mem.padded.unknown" p6RoundTrip [p6 5 2],
  good "packed.mem.byte" (pfn #[pkQ] #[⟨1, pkPQ, .alloc⟩, ⟨2, pkPQ, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), ⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4, ret 6 (.inst 5)])
    [pkq 5 false 10] (u8 165),
  -- A bit-pointer `&q.c` reads and writes bits 4 … 7 of the host byte only.
  onQ "packed.bitptr.load" pkPQ #[⟨1, pkBpU4, .fieldPtr (.inst 0) 2⟩, load 2 pkU4 1, ret 3 (.inst 2)]
    (.val (pkInt 4 2)),
  onQ "packed.bitptr.load.bool" pkPQ #[⟨1, pkBpB, .fieldPtr (.inst 0) 1⟩, load 2 tBool 1,
    ret 3 (.inst 2)] (.val (.bool true)),
  onQ "packed.bitptr.store" pkPQ #[⟨1, pkBpU4, .fieldPtr (.inst 0) 2⟩, store 2 1 (.int pkU4 9),
    load 3 pkQ 0, ret 4 (.inst 3)] (.val (pkq 0 true 9)),
  -- `undefined` through a bit-pointer: only the field's bits are undefined.
  onQ "packed.bitptr.store.undef" pkPQ #[⟨1, pkBpU4, .fieldPtr (.inst 0) 2⟩, store 2 1 (.undef pkU4),
    ⟨3, pkBpB, .fieldPtr (.inst 0) 1⟩, load 4 tBool 3, ret 5 (.inst 4)] (.val (.bool true)),
  onQ "packed.bitptr.store.undef.load" pkPQ #[⟨1, pkBpU4, .fieldPtr (.inst 0) 2⟩,
    store 2 1 (.undef pkU4), load 3 pkU4 1, ret 4 (.inst 3)] (.err .unspecified),
  -- A bit-pointer stored in a block and loaded again.
  onQ "packed.bitptr.in.mem" pkBpU4 #[⟨1, pkPBp, .alloc⟩, ⟨2, pkPBp, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), load 4 pkBpU4 2, load 5 pkU4 4, ret 6 (.inst 5)] (.val (pkInt 4 2)),
  -- A field at a byte boundary that fills its bytes has a plain pointer: `&w.w` is byte 1.
  ⟨"packed.byteptr", withBytes fun p => exec (pfn #[pkPW] #[⟨1, tPU8, .fieldPtr (.inst 0) 2⟩,
    load 2 tU8 1, ret 3 (.inst 2)]) [.ptr p], .val (u8 20)⟩,
  -- At a big-endian target bit 8 is not in byte 1: no meaning here.
  ⟨"packed.byteptr.bigendian", withBytes fun p => exec { pfn #[pkPW] #[⟨1, tPU8, .fieldPtr (.inst 0) 2⟩,
    load 2 tU8 1, ret 3 (.inst 2)] with dialect := { llvm .v0_17_1 with endian := .big } } [.ptr p], .stuck⟩,
  -- A field pointer whose type has another bit offset, or a byte pointer to a field inside a byte.
  onQ "packed.bitptr.offset.mismatch" pkPQ #[⟨1, pkBpBad, .fieldPtr (.inst 0) 2⟩, load 2 pkU4 1,
    ret 3 (.inst 2)] .stuck,
  onQ "packed.byteptr.inside" pkPQ #[⟨1, tPU8, .fieldPtr (.inst 0) 2⟩, load 2 tU8 1, ret 3 (.inst 2)]
    .stuck,
  -- An export without `vector_index` may mean a vector lane pointer: no meaning here.
  onQ "packed.bitptr.lane.unknown" pkBpLane #[load 1 pkU4 0, ret 2 (.inst 1)] .stuck,
  -- `*align(1:6:1) u3`: the field's bits end past the host byte (Sema checks only the offset).
  onQ "packed.bitptr.past.host" pkBpOver #[store 1 0 (.int pkU3 7), ret 2 (cU8 0)] .stuck,
  -- A signed field reads its bits with its sign: 45 = 0b00101_101 is `a = -3`, `b = 5`.
  good "packed.bitcast.signed" (pun tU8 pkS3 (.bitcast false)) [u8 45]
    (.ofList [.int true 3 (BitVec.ofInt 3 (-3)), pkInt 5 5]),
  -- `@bitCast` between packed structs of one bit size: `R { e = 2, r = 1 }` is byte 6.
  good "packed.bitcast.packed" (pun pkR pkQ (.bitcast false)) [.ofList [pkInt 2 2, pkInt 6 1]]
    (pkq 6 false 0),
  good "packed.cmp.enum" (pbin pkR tBool (.cmp .eq)) [.ofList [pkInt 2 2, pkInt 6 1],
    .ofList [pkInt 2 2, pkInt 6 1]] (.bool true),
  -- A store into `a` (bits 0 … 2) keeps `b` and `c`: byte 40 becomes 45.
  onQ "packed.bitptr.store.keeps" pkPQ #[⟨1, pkBpU3, .fieldPtr (.inst 0) 0⟩, store 2 1 (.int pkU3 5),
    load 3 pkQ 0, ret 4 (.inst 3)] (.val (pkq 5 true 2)),
  -- `&(&o.mid).b`: the bit-pointer base's offset 4 plus `b`'s offset 4 in `I` is bit 8 of the
  -- 2-byte host (`10, 20`): the byte 20.
  ⟨"packed.bitptr.nested", withBytes fun p => exec (pfn #[pkPO] #[⟨1, pkBpI, .fieldPtr (.inst 0) 1⟩,
    ⟨2, pkBpIb, .fieldPtr (.inst 1) 1⟩, load 3 tU8 2, ret 4 (.inst 3)]) [.ptr p], .val (u8 20)⟩,
  -- At a big-endian target bit 8 of the 2-byte host is in its first byte: 10, and a store changes that byte.
  ⟨"packed.bitptr.bigendian", withBytes fun p => exec { pfn #[pkPO] #[⟨1, pkBpI, .fieldPtr (.inst 0) 1⟩,
    ⟨2, pkBpIb, .fieldPtr (.inst 1) 1⟩, load 3 tU8 2, ret 4 (.inst 3)] with
      dialect := { llvm .v0_17_1 with endian := .big } } [.ptr p], .val (u8 10)⟩,
  ⟨"packed.bitptr.bigendian.store", withBytes fun p => exec { pfn #[pkBpIb, tPU8]
    #[store 2 0 (cU8 77), load 3 tU8 1, ret 4 (.inst 3)] with
      dialect := { llvm .v0_17_1 with endian := .big } } [.ptr p, .ptr p], .val (u8 77)⟩]

/-! ## Floats

A float is its bits; the literals are IEEE encodings written out (`f64` `1.0` is
`0x3FF0000000000000`), the expected results computed independently with exact rationals. The
model's NaN is the canonical quiet NaN (`f64` `0x7FF8000000000000`, `f80` `0x7FFFC000000000000000`). -/

def fv (fmt : Zig.FloatFmt) (bits : Nat) : Value := .float fmt ⟨BitVec.ofNat fmt.width bits⟩
def d (bits : Nat) : Value := fv .f64 bits
def s32 (bits : Nat) : Value := fv .f32 bits

def d1 := d 0x3FF0000000000000
def d2 := d 0x4000000000000000
def d3 := d 0x4008000000000000
def dHalf3 := d 0x3FF8000000000000
def dNaN := d 0x7FF8000000000000
def dNaNp := d 0x7FF8000000000001

/-- `f` with the dialect `dl`. -/
def withDialect (dl : Dialect) (f : Func) : Func := { f with dialect := dl }

def aarch64 : Dialect := { Dialect.ofVersion .v0_17_1 with arch := "aarch64", os := "macos" }

/-- An LLVM Debug build for aarch64 without `fullfp16`. -/
def aarch64Debug : Dialect := { Dialect.ofVersion .v0_17_1 with
  arch := "aarch64", os := "linux", backend := Target.llvmBackend, buildMode := "Debug",
  features := #["fp_armv8"] }

/-- `op` on `f64` `(1, 2)`, `(2, 2)` and `(2, 1)`. -/
def fcmpRow (label : String) (op : CmpOp) (lt eq gt : Bool) : List Check := [
  good s!"float.cmp.{label}.less" (bin tF64 tBool (.cmp op)) [d1, d2] (.bool lt),
  good s!"float.cmp.{label}.equal" (bin tF64 tBool (.cmp op)) [d2, d2] (.bool eq),
  good s!"float.cmp.{label}.greater" (bin tF64 tBool (.cmp op)) [d2, d1] (.bool gt)]

/-- `f(p, x) = (p.* = x; p.*)` on an 8-byte block. -/
def storeLoadF64 (f : Func) (x : Value) : Zig.MemM Value := do
  let p ← Zig.allocStack 8 8
  exec f [.ptr p, x]

def roundTripF64 : Func := fn #[tPF64, tF64] #[store 2 0 (.inst 1), load 3 tF64 0, ret 4 (.inst 3)]

def mulAdd (t : TyId) : Func :=
  fn #[t, t, t] #[⟨3, t, .mulAdd (.inst 0) (.inst 1) (.inst 2)⟩, ret 4 (.inst 3)]

/-- `@divExact(a, b)` on `f64` with safety: `r = div_trunc(a, b)` under Sema's
`exactDivisionRemainder` check of `r == @floor(r)` (`rnd`: another rounding, which is not that
check), as `Normalize` reads it (`markExactDivs`). -/
def divExactSafe (rnd : FloatRoundOp := .floor) : Func :=
  let f := fn #[tF64, tF64] #[⟨2, tF64, .div .divTrunc (.inst 0) (.inst 1)⟩,
    ⟨3, tF64, .floatRound rnd (.inst 2)⟩, ⟨4, tBool, .cmp .eq (.inst 2) (.inst 3)⟩,
    ⟨5, tVoid, .block #[⟨6, tNoret, .condBr (.inst 4) #[⟨7, tNoret, .br 5 .void⟩]
      #[⟨8, tNoret, .call (.func (fullPanic "exactDivisionRemainder") true none) #[]⟩,
        ⟨9, tNoret, .unreach⟩]⟩]⟩,
    ret 10 (.inst 2)]
  { f with body := markExactDivs f.body }

/-- `divExactSafe` on `@Vector(2, f64)`: the check is of the `@reduce(.And, …)` of the lanes' comparison. -/
def vecDivExactSafe : Func :=
  let f := fn #[tV2F64, tV2F64] #[⟨2, tV2F64, .div .divTrunc (.inst 0) (.inst 1)⟩,
    ⟨3, tV2F64, .floatRound .floor (.inst 2)⟩, ⟨4, tV2B, .cmp .eq (.inst 2) (.inst 3)⟩,
    ⟨11, tBool, .reduce .and (.inst 4)⟩,
    ⟨5, tVoid, .block #[⟨6, tNoret, .condBr (.inst 11) #[⟨7, tNoret, .br 5 .void⟩]
      #[⟨8, tNoret, .call (.func (fullPanic "exactDivisionRemainder") true none) #[]⟩,
        ⟨9, tNoret, .unreach⟩]⟩]⟩,
    ret 10 (.inst 2)]
  { f with body := markExactDivs f.body }

def fdiv (op : DivOp) (t : TyId := tF64) : Func := bin t t (.div op)

/-- `Sem.unsupported` gives instruction `id` of `f` (at the top level) a reason, or none, if its operands have the
type `ty`. -/
def coverage (name : String) (f : Func) (id : InstId) (outside : Bool) (ty : TyId := tF64) : Check :=
  ⟨name, pure (.bool ((f.body.find? (·.id == id)).any fun i =>
    !(unsupported f (fun _ => false) (fun _ => some ty) (fun _ => true) (fun _ => none) i).isEmpty)),
    .val (.bool outside)⟩

/-- The division family on floats: one rounded division, then the rounding to an integer; `@rem`
and `@mod` exact; no check of the divisor. -/
def floatDivChecks : List Check := [
  good "float.div.trunc" (fdiv .divTrunc) [d3, d2] d1,
  good "float.div.trunc.negative" (fdiv .divTrunc) [d 0xC008000000000000, d2] (d 0xBFF0000000000000),
  good "float.div.trunc.zero.sign" (fdiv .divTrunc) [d 0xBFF0000000000000, d2] (d 0x8000000000000000),
  good "float.div.trunc.by.zero" (fdiv .divTrunc) [d1, d 0] (d 0x7FF0000000000000),
  good "float.div.trunc.nan" (fdiv .divTrunc) [dNaNp, d1] dNaN,
  good "float.div.floor" (fdiv .divFloor) [d 0xC008000000000000, d2] (d 0xC000000000000000),
  good "float.div.floor.subnormal" (fdiv .divFloor) [d 0x8000000000000001, d1] (d 0xBFF0000000000000),
  good "float.div.ceil" (fdiv .divCeil) [d3, d2] d2,
  -- `div_exact` (no safety): every inexact quotient is illegal, an infinite or NaN one too.
  good "float.div.exact" (fdiv .divExact) [d 0x4018000000000000, d3] d2,
  bad "float.div.exact.inexact" (fdiv .divExact) [d3, d2] .illegal,
  bad "float.div.exact.by.zero" (fdiv .divExact) [d1, d 0] .illegal,
  -- With safety: an inexact quotient is illegal behaviour, and Sema's check panics for a NaN one.
  good "float.div.exact.checked" divExactSafe [d 0x4018000000000000, d3] d2,
  bad "float.div.exact.checked.inexact" divExactSafe [d3, d2] .illegal,
  bad "float.div.exact.checked.by.zero" divExactSafe [d1, d 0] .illegal,
  bad "float.div.exact.checked.nan" divExactSafe [d 0, d 0] .panic,
  coverage "float.div.exact.checked.inside" divExactSafe 2 false,
  -- A check that compares with another rounding is not `@divExact`'s: `@divTrunc`.
  good "float.div.trunc.ceil.check.inexact" (divExactSafe .ceil) [d3, d2] d1,
  coverage "float.div.trunc.ceil.check" (divExactSafe .ceil) 2 false,
  coverage "float.div.trunc.inside" (fdiv .divTrunc) 2 false,
  -- `@rem` takes the dividend's sign, `@mod` the divisor's.
  good "float.rem" (fdiv .rem) [d 0xC01C000000000000, d2] (d 0xBFF0000000000000),
  good "float.mod" (fdiv .mod) [d 0xC01C000000000000, d2] d1,
  good "float.rem.zero.sign" (fdiv .rem) [d 0xC000000000000000, d1] (d 0x8000000000000000),
  good "float.rem.by.zero" (fdiv .rem) [d 0x401C000000000000, d 0] dNaN,
  good "float.rem.by.inf" (fdiv .rem) [d3, d 0x7FF0000000000000] d3,
  good "float.rem.of.inf" (fdiv .rem) [d 0x7FF0000000000000, d1] dNaN,
  good "float.rem.subnormal" (fdiv .rem) [d 3, d 2] (d 1),
  -- Every format.
  good "float.div.trunc.f16" (fdiv .divTrunc tF16) [fv .f16 0x4700, fv .f16 0x4000] (fv .f16 0x4200),
  good "float.mod.f32" (fdiv .mod tF32) [s32 0xC0E00000, s32 0x40000000] (s32 0x3F800000),
  good "float.rem.f80" (fdiv .rem tF80) [fv .f80 0x4001E000000000000000, fv .f80 0x40008000000000000000]
    (fv .f80 0x3FFF8000000000000000),
  good "float.div.floor.f128" (fdiv .divFloor tF128)
    [fv .f128 0xC0008000000000000000000000000000, fv .f128 0x40000000000000000000000000000000]
    (fv .f128 0xC0000000000000000000000000000000),
  -- An `f80` unnormal: group C of `@rem`; a NaN to the x87 division; soft-float on aarch64.
  bad "float.rem.f80.unnormal" (fdiv .rem tF80) [fv .f80 0x3FFF0000000000000000, fv .f80 0x3FFF8000000000000000]
    .unspecified,
  good "float.div.trunc.f80.unnormal" (fdiv .divTrunc tF80)
    [fv .f80 0x3FFF0000000000000000, fv .f80 0x3FFF8000000000000000] (fv .f80 0x7FFFC000000000000000),
  bad "float.div.trunc.f80.unnormal.aarch64" (withDialect aarch64 (fdiv .divTrunc tF80))
    [fv .f80 0x3FFF0000000000000000, fv .f80 0x3FFF8000000000000000] .unspecified]

/-- Zig `v` on x86_64-linux by the LLVM backend, or by `backend`. -/
def x86At (v : ZigVersion) (backend : String := Target.llvmBackend) : Dialect :=
  { Dialect.ofVersion v with arch := "x86_64", os := "linux", backend }

/-- `x86At` with `--float-semantics compiler-rt`. -/
def rtAt (v : ZigVersion) (backend : String := Target.llvmBackend) : Dialect :=
  { x86At v backend with floatSemantics := .compilerRt }

/-- `rtAt` by the self-hosted backend, which calls every helper itself. -/
def rtSelf (v : ZigVersion) : Dialect := rtAt v "stage2_x86_64"

def f128MinNormal := fv .f128 0x00010000000000000000000000000000
def f128Two := fv .f128 0x40000000000000000000000000000000
/-- An `f80` pseudo-denormal (exponent 0, integer bit set): the model's value `2⁻¹⁶³⁸²`. -/
def f80Pseudo := fv .f80 0x00008000000000000000
/-- The normal number with the same value: `__fmodx` compares the encodings and returns the dividend. -/
def f80Smallest := fv .f80 0x00018000000000000000
/-- `2⁻¹⁵` in `f80` and in `f128`. -/
def f80Tiny := fv .f80 0x3FF08000000000000000
def f128Tiny := fv .f128 0x3FF00000000000000000000000000000
/-- `1 + 2⁻³²` and `2⁻²⁰⁰`. -/
def f80X := fv .f80 0x3FFF8000000080000000
def f80Z := fv .f80 0x3F378000000000000000
/-- `(2 - 2⁻¹¹²)·2³⁰` and `(2 - 2⁻¹¹²)·2³¹` as `f128`. -/
def f128X30 := fv .f128 0x401dffffffffffffffffffffffffffff
def f128X31 := fv .f128 0x401effffffffffffffffffffffffffff

/-- `--float-semantics compiler-rt` (`Dialect.floatSemantics`): the routines of the reference
target where they differ from IEEE, each against the same input at `ieee`. -/
def floatRtChecks : List Check := [
  -- Before Zig 0.16.0 compiler_rt's `f128` division flushes a subnormal quotient to zero.
  good "float.div.f128.subnormal" (withDialect (.ofVersion .v0_15_2) (bin tF128 tF128 .divFloat))
    [f128MinNormal, f128Two] (fv .f128 0x00008000000000000000000000000000),
  good "float.rt.div.f128.flush" (withDialect (rtAt .v0_15_2) (bin tF128 tF128 .divFloat))
    [f128MinNormal, f128Two] (fv .f128 0),
  -- `@divFloor` floors the flushed quotient: `-0`, where the IEEE quotient floors to `-1`.
  good "float.div.floor.f128.subnormal" (withDialect (.ofVersion .v0_15_2) (fdiv .divFloor tF128))
    [fv .f128 0x80010000000000000000000000000000, f128Two] (fv .f128 0xbfff0000000000000000000000000000),
  good "float.rt.div.floor.f128.flush" (withDialect (rtAt .v0_15_2) (fdiv .divFloor tF128))
    [fv .f128 0x80010000000000000000000000000000, f128Two] (fv .f128 0x80000000000000000000000000000000),
  -- 0.17.1's `f80` `@trunc` leaves a pseudo-denormal whose `f128` extension is zero unspecified.
  good "float.trunc.f80.pseudo" (withDialect (.ofVersion .v0_17_1) (un tF80 tF80 (.floatRound .trunc)))
    [f80Pseudo] (fv .f80 0),
  bad "float.rt.trunc.f80.pseudo" (withDialect (rtAt .v0_17_1) (un tF80 tF80 (.floatRound .trunc)))
    [f80Pseudo] .unspecified,
  good "float.rt.trunc.f80.pseudo.016" (withDialect (rtAt .v0_16_0) (un tF80 tF80 (.floatRound .trunc)))
    [f80Pseudo] (fv .f80 0),
  -- Before 0.16.0 `@floor` extends an `f80` to `f128`, which drops a pseudo-denormal's integer bit.
  good "float.floor.f80.pseudo" (withDialect (.ofVersion .v0_15_2) (un tF80 tF80 (.floatRound .floor)))
    [fv .f80 0x80008000000000000000] (fv .f80 0xBFFF8000000000000000),
  good "float.rt.floor.f80.pseudo.legacy" (withDialect (rtSelf .v0_15_2) (un tF80 tF80 (.floatRound .floor)))
    [fv .f80 0x80008000000000000000] (fv .f80 0x80000000000000000000),
  -- compiler_rt's soft `f128` multiply (`mulf3`) and `fmaq` round `x²` of
  -- `x = (2 - 2⁻¹¹²)·2³⁰` one unit lower than IEEE (`tests/review/Floats.lean`).
  good "float.mul.f128" (bin tF128 tF128 (.arith .mul .checked)) [f128X30, f128X30]
    (fv .f128 0x403cfffffffffffffffffffffffffffe),
  good "float.rt.mul.f128" (withDialect (rtAt .v0_16_0) (bin tF128 tF128 (.arith .mul .checked)))
    [f128X31, f128X31] (fv .f128 0x403efffffffffffffffffffffffffffd),
  good "float.muladd.f128" (withDialect (.ofVersion .v0_16_0) (mulAdd tF128)) [f128X30, f128X30, fv .f128 0]
    (fv .f128 0x403cfffffffffffffffffffffffffffe),
  good "float.rt.muladd.f128" (withDialect (rtAt .v0_16_0) (mulAdd tF128)) [f128X30, f128X30, fv .f128 0]
    (fv .f128 0x403cfffffffffffffffffffffffffffd)]

/-- An operation that the build computes in several ways (`Dialect.severalRoutes`, docs/floats.md
§Routes): no value where they differ, each beside the build with one route or operands on which
they agree. -/
def floatRouteChecks : List Check := [
  -- `f128` `*` and `/`: LLVM lowers them on x86_64 from 0.17.1, on aarch64-linux at every version.
  bad "float.routes.mul.f128" (withDialect (rtAt .v0_17_1) (bin tF128 tF128 (.arith .mul .checked)))
    [f128X31, f128X31] .unspecified,
  good "float.routes.mul.f128.agree" (withDialect (rtAt .v0_17_1) (bin tF128 tF128 (.arith .mul .checked)))
    [f128Two, f128Two] (fv .f128 0x40010000000000000000000000000000),
  bad "float.routes.div.f128" (withDialect { rtAt .v0_15_2 with arch := "aarch64" } (bin tF128 tF128 .divFloat))
    [f128MinNormal, f128Two] .unspecified,
  -- The quotients differ, and truncate to one value.
  good "float.routes.div.trunc.f128" (withDialect { rtAt .v0_15_2 with arch := "aarch64" } (fdiv .divTrunc tF128))
    [f128MinNormal, f128Two] (fv .f128 0),
  bad "float.routes.div.exact.f128" (withDialect { rtAt .v0_15_2 with arch := "aarch64" } (fdiv .divExact tF128))
    [f128MinNormal, f128Two] .unspecified,
  -- A backend without a row: every operation has the routes.
  bad "float.routes.unrecorded" (withDialect (rtAt .v0_16_0 "stage2_c") (bin tF128 tF128 (.arith .mul .checked)))
    [f128X31, f128X31] .unspecified,
  -- `f80` on x86_64: `@rem` and `@mod` of a pseudo-denormal, the legacy `@floor`, `@floatCast`.
  bad "float.routes.rem.f80" (withDialect (rtAt .v0_16_0) (fdiv .rem tF80)) [f80Pseudo, f80Smallest] .unspecified,
  bad "float.routes.mod.f80" (withDialect (rtAt .v0_16_0) (fdiv .mod tF80)) [f80Pseudo, f80Smallest] .unspecified,
  good "float.routes.rem.f80.self" (withDialect (rtSelf .v0_16_0) (fdiv .rem tF80)) [f80Pseudo, f80Smallest] f80Pseudo,
  bad "float.routes.floor.f80" (withDialect (rtAt .v0_15_2) (un tF80 tF80 (.floatRound .floor)))
    [fv .f80 0x80008000000000000000] .unspecified,
  bad "float.routes.ceil.f80" (withDialect (rtAt .v0_15_2) (un tF80 tF80 (.floatRound .ceil)))
    [f80Pseudo] .unspecified,
  bad "float.routes.conv.f80" (withDialect (rtAt .v0_16_0) (un tF80 tF16 .floatConv)) [f80Tiny] .unspecified,
  good "float.routes.conv.f80.self" (withDialect (rtSelf .v0_16_0) (un tF80 tF16 .floatConv)) [f80Tiny] (fv .f16 0),
  good "float.routes.conv.f80.ieee" (withDialect (x86At .v0_16_0) (un tF80 tF16 .floatConv)) [f80Tiny] (fv .f16 0x200),
  -- 0.17.1 merges the conversions of an `f80` to `f128` and on to `f16`.
  bad "float.routes.conv.f128" (withDialect (rtAt .v0_17_1) (un tF128 tF16 .floatConv)) [f128Tiny] .unspecified,
  good "float.routes.conv.f128.016" (withDialect (rtAt .v0_16_0) (un tF128 tF16 .floatConv)) [f128Tiny] (fv .f16 0x200),
  -- `@sqrt` before 0.16.0 through `f64`: a legacy profile's build may round correctly.
  bad "float.routes.sqrt.f128" (withDialect (.ofVersion .v0_15_2) (un tF128 tF128 .sqrt)) [f128Two] .unspecified,
  -- `@mulAdd`: the helper's NaN for a far larger addend, which Debug's `x * 1 + c` does not give.
  bad "float.routes.muladd.f64" (withDialect (rtAt .v0_16_0) (mulAdd tF64))
    [d 0x3FB0000000000000, d1, d 0x7FE0000000000000] .unspecified,
  good "float.routes.muladd.f64.self" (withDialect (rtSelf .v0_16_0) (mulAdd tF64))
    [d 0x3FB0000000000000, d1, d 0x7FE0000000000000] dNaN,
  good "float.routes.muladd.f64.017" (withDialect (rtAt .v0_17_1) (mulAdd tF64))
    [d 0x3FB0000000000000, d1, d 0x7FE0000000000000] (d 0x7FE0000000000000),
  -- `f80` rounds through `f128` in `ieee` mode too: `(1 + 2⁻³²)² + 2⁻²⁰⁰`.
  bad "float.routes.muladd.f80" (withDialect (x86At .v0_17_1) (mulAdd tF80)) [f80X, f80X, f80Z] .unspecified,
  good "float.routes.muladd.f80.self" (withDialect (x86At .v0_17_1 "stage2_x86_64") (mulAdd tF80)) [f80X, f80X, f80Z]
    (fv .f80 0x3FFF8000000100000000),
  -- `f16` through `f32` up to 0.16.0; the self-hosted backend's `__fmah` alone has that value.
  bad "float.routes.muladd.f16" (withDialect (x86At .v0_16_0) (mulAdd tF16))
    [fv .f16 0x3fac, fv .f16 0x42cf, fv .f16 0x8281] .unspecified,
  -- wasm32's `f64` multiplication and addition.
  good "float.routes.muladd.f16.mul.add" (withDialect
      { Dialect.ofVersion .v0_17_1 with arch := "wasm32", os := "wasi", backend := Target.llvmBackend }
      (mulAdd tF16)) [fv .f16 0x3fac, fv .f16 0x42cf, fv .f16 0x8281] (fv .f16 0x4687)]

def floatChecks : List Check := [
  -- Arithmetic rounds to nearest, ties to even; the overflow mode plays no part.
  good "float.add" (bin tF64 tF64 (.arith .add .checked)) [d1, d2] d3,
  good "float.sub" (bin tF64 tF64 (.arith .sub .wrap)) [d3, d1] d2,
  good "float.mul" (bin tF64 tF64 (.arith .mul .checked)) [dHalf3, d2] d3,
  good "float.add.rounds" (bin tF32 tF32 (.arith .add .checked)) [s32 0x4B800000, s32 0x3F800000]
    (s32 0x4B800000),
  good "float.mul.nan" (bin tF64 tF64 (.arith .mul .checked)) [d 0, d 0x7FF0000000000000] dNaN,
  stuckOn "float.add.format" (fn #[tF32, tF32] #[⟨2, tF64, .arith .add .checked (.inst 0) (.inst 1)⟩,
    ret 3 (.inst 2)]) [s32 0x3F800000, s32 0x3F800000],
  good "float.div" (bin tF64 tF64 .divFloat) [d3, d2] dHalf3,
  good "float.div.zero" (bin tF64 tF64 .divFloat) [d1, d 0] (d 0x7FF0000000000000),
  good "float.max" (bin tF64 tF64 (.minMax true)) [d1, d2] d2,
  good "float.min" (bin tF64 tF64 (.minMax false)) [d1, d2] d1,
  good "float.max.nan" (bin tF64 tF64 (.minMax true)) [dNaN, d1] d1,
  bad "float.max.zeros" (bin tF64 tF64 (.minMax true)) [d 0, d 0x8000000000000000] .unspecified,
  -- `@mulAdd` rounds once: `(1 + 2⁻³⁰)² - (1 + 2⁻²⁹)` is `2⁻⁶⁰`, where a rounded product gives 0.
  good "float.muladd" (mulAdd tF64) [d 0x3FF0000000400000, d 0x3FF0000000400000, d 0xBFF0000000800000]
    (d 0x3C30000000000000),
  -- `f16`: through `f64` from Zig 0.17.1 (the legacy profile: x86_64's routine), through `f32` before.
  good "float.muladd.f16.f64" (mulAdd tF16) [fv .f16 0x3fac, fv .f16 0x42cf, fv .f16 0x8281] (fv .f16 0x4687),
  -- `@mod` of 7 and -2: the remainder 1 with LLVM; the self-hosted backend adds the divisor once.
  good "float.mod.llvm" (withDialect (x86At .v0_17_1) (fdiv .mod)) [d 0x401C000000000000, d 0xC000000000000000] d1,
  good "float.mod.self" (withDialect (x86At .v0_17_1 "stage2_x86_64") (fdiv .mod))
    [d 0x401C000000000000, d 0xC000000000000000] (d 0xBFF0000000000000),
  good "float.muladd.f16.f32" (withDialect (x86At .v0_16_0 "stage2_x86_64") (mulAdd tF16))
    [fv .f16 0x3fac, fv .f16 0x42cf, fv .f16 0x8281] (fv .f16 0x4688),
  -- An aarch64 Debug build of 0.17.1 takes either route: no value where they differ.
  bad "float.muladd.f16.either" (withDialect aarch64Debug (mulAdd tF16))
    [fv .f16 0x3fac, fv .f16 0x42cf, fv .f16 0x8281] .unspecified,
  good "float.muladd.f16.either.agree" (withDialect aarch64Debug (mulAdd tF16))
    [fv .f16 0x3e00, fv .f16 0x4000, fv .f16 0x3c00] (fv .f16 0x4400),
  -- The sign-bit operations keep a NaN's payload.
  good "float.neg" (un tF64 tF64 .neg) [d1] (d 0xBFF0000000000000),
  good "float.neg.nan" (un tF64 tF64 .neg) [dNaNp] (d 0xFFF8000000000001),
  good "float.abs" (un tF64 tF64 .abs) [d 0xC000000000000000] d2,
  good "float.sqrt" (un tF64 tF64 .sqrt) [d 0x4010000000000000] d2,
  good "float.sqrt.negative" (un tF64 tF64 .sqrt) [d 0xBFF0000000000000] dNaN,
  -- `f128` `@sqrt(2)`: correctly rounded from Zig 0.16.0, through `f64` before.
  good "float.sqrt.f128" (un tF128 tF128 .sqrt) [fv .f128 0x40000000000000000000000000000000]
    (fv .f128 0x3fff6a09e667f3bcc908b2fb1366ea95),
  good "float.sqrt.f128.legacy" (withDialect (x86At .v0_15_2) (un tF128 tF128 .sqrt))
    [fv .f128 0x40000000000000000000000000000000] (fv .f128 0x3fff6a09e667f3bcd000000000000000),
  good "float.floor" (un tF64 tF64 (.floatRound .floor)) [dHalf3] d1,
  good "float.ceil" (un tF64 tF64 (.floatRound .ceil)) [dHalf3] d2,
  good "float.trunc" (un tF64 tF64 (.floatRound .trunc)) [d 0xBFF8000000000000] (d 0xBFF0000000000000),
  good "float.round" (un tF64 tF64 (.floatRound .round)) [d 0x4004000000000000] d3,
  -- Conversions.
  good "float.conv.narrow" (un tF64 tF32 .floatConv) [d 0x3FB999999999999A] (s32 0x3DCCCCCD),
  good "float.conv.widen" (un tF32 tF64 .floatConv) [s32 0x3F800000] d1,
  -- An `f80` pseudo-denormal has no defined `f128` extension.
  bad "float.conv.f80.pseudo" (un tF80 tF128 .floatConv) [fv .f80 0x00008000000000000000] .unspecified,
  good "float.from.int.signed" (un tI8 tF64 .floatFromInt) [i8 (-3)] (d 0xC008000000000000),
  good "float.from.int.unsigned" (un tU8 tF32 .floatFromInt) [u8 255] (s32 0x437F0000),
  good "float.to.int" (un tF64 tI8 (.intFromFloat true)) [d 0xC004000000000000] (i8 (-2)),
  bad "float.to.int.overflow" (un tF64 tU8 (.intFromFloat true)) [d 0x4072C00000000000] .overflow,
  bad "float.to.int.overflow.unsafe" (un tF64 tU8 (.intFromFloat false)) [d 0x4072C00000000000] .illegal,
  bad "float.to.int.nan" (un tF64 tU8 (.intFromFloat true)) [dNaN] .illegal,
  -- Comparisons: a NaN is unordered, `-0 == +0`.
  good "float.cmp.nan.eq" (bin tF64 tBool (.cmp .eq)) [dNaN, dNaN] (.bool false),
  good "float.cmp.nan.ne" (bin tF64 tBool (.cmp .ne)) [dNaN, dNaN] (.bool true),
  good "float.cmp.nan.lt" (bin tF64 tBool (.cmp .lt)) [dNaN, d1] (.bool false),
  good "float.cmp.zeros" (bin tF64 tBool (.cmp .eq)) [d 0, d 0x8000000000000000] (.bool true),
  -- `@bitCast` between a float and an integer of its width; a NaN has no bits.
  good "float.bitcast.to.int" (un tF32 tU32 (.bitcast false)) [s32 0x3F800000] (u32 0x3F800000),
  good "float.bitcast.of.int" (un tU64 tF64 (.bitcast false)) [u64 0x3FF0000000000000] d1,
  bad "float.bitcast.nan" (un tF64 tU64 (.bitcast false)) [dNaNp] .unspecified,
  stuckOn "float.bitcast.width" (un tF64 tU32 (.bitcast false)) [d1],
  -- Constants are their bits, NaN payloads included.
  good "float.const" (fn #[] #[ret 0 (.float tF64 0x7FF8000000000001)]) [] dNaNp,
  good "float.const.opt" (fn #[] #[ret 0 (.optSome tOptF32 (.float tF32 0x3FC00000))]) []
    (.optSome (s32 0x3FC00000)),
  good "float.wrap.optional" (un tF32 tOptF32 .wrapOptional) [s32 0x3FC00000] (.optSome (s32 0x3FC00000)),
  stuckOn "float.arg.format" (fn #[tF64] #[ret 1 (.inst 0)]) [s32 0x3F800000],
  -- Memory: the bits as an integer of the width; a NaN's bytes are undefined.
  ⟨"float.mem.round.trip", storeLoadF64 roundTripF64 dHalf3, .val dHalf3⟩,
  ⟨"float.mem.nan", storeLoadF64 roundTripF64 dNaNp, .err .unspecified⟩,
  ⟨"float.mem.int.bytes", (do
      let p ← Zig.allocStack 8 8
      Zig.store 8 p (0x3FF8000000000000 : BitVec 64)
      exec (fn #[tPF64] #[load 1 tF64 0, ret 2 (.inst 1)]) [.ptr p]), .val dHalf3⟩,
  -- Under an alignment cap the generated code has another encoding: not modelled.
  ⟨"float.mem.capped", storeLoadF64 { roundTripF64 with
      layouts := layouts.set! tF64 { size := some 8, align := some 4 } } dHalf3, .stuck⟩,
  -- On aarch64 `f80` is soft-float: an operation on a noncanonical encoding (here an unnormal) is
  -- unspecified, except a sign-bit operation. On x86_64 the unnormal is a NaN.
  good "float.f80.unnormal" (bin tF80 tF80 (.arith .add .checked))
    [fv .f80 0x3FFF0000000000000000, fv .f80 0x3FFF8000000000000000] (fv .f80 0x7FFFC000000000000000),
  bad "float.f80.unnormal.aarch64" (withDialect aarch64 (bin tF80 tF80 (.arith .add .checked)))
    [fv .f80 0x3FFF0000000000000000, fv .f80 0x3FFF8000000000000000] .unspecified,
  good "float.f80.unnormal.aarch64.neg" (withDialect aarch64 (un tF80 tF80 .neg))
    [fv .f80 0x3FFF0000000000000000] (fv .f80 0xBFFF0000000000000000),
  stuckOn "float.libm" (un tF64 tF64 (.libm .sin)) [d1]] ++
  floatDivChecks ++ floatRtChecks ++ floatRouteChecks ++
  fcmpRow "lt" .lt true false false ++ fcmpRow "le" .le true true false ++
  fcmpRow "gt" .gt false false true ++ fcmpRow "ge" .ge false true true ++
  fcmpRow "eq" .eq false true false ++ fcmpRow "ne" .ne true false true

/-! ## Bulk memory, slicing and parent pointers -/

/-- A function of the parameter types `pts`, run on the four bytes with the arguments `args p`. -/
def onBytesN (name : String) (pts : Array TyId) (args : Zig.Ptr → List Value) (body : Array Inst)
    (want : Outcome) : Check :=
  ⟨name, withBytes fun p => exec (fn pts body) (args p), want⟩

/-- `@memcpy` (`move`: `@memmove`) from the slice `src p` to the slice `dst p`, then item 3 of the
bytes. -/
def copy (name : String) (move : Bool) (dst src : Zig.Ptr → Value) (want : Outcome)
    (st : TyId := tSlice) : Check :=
  onBytesN name #[tSlice, st, tMany] (fun p => [dst p, src p, .ptr p])
    #[⟨3, tVoid, .memcpy move (.inst 0) (.inst 1)⟩, ⟨4, tU8, .ptrElemVal (.inst 2) (cIdx 3)⟩,
      ret 5 (.inst 4)] want

def at2 (p : Zig.Ptr) : Value := .slice ⟨p.elem 1 2, 2⟩
def front (n : Nat) (p : Zig.Ptr) : Value := .slice ⟨p, BitVec.ofNat 64 n⟩

/-- The body that stores the slice parameter in a block, then takes the field `len` (its length) or
not (its item pointer) through a pointer to it. -/
def sliceField (len : Bool) (rest : Array Inst) : Array Inst :=
  #[⟨1, tPSlice, .alloc⟩, ⟨2, tPSlice, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0),
    ⟨4, if len then tPU64 else tPMany, .sliceFieldPtr len (.inst 2)⟩] ++ rest

def bulkChecks : List Check := [
  onBytes "bulk.memset.slice" tSlice whole #[⟨1, tVoid, .memset (.inst 0) (cU8 7)⟩,
    ⟨2, tU8, .sliceElemVal (.inst 0) (cIdx 3)⟩, ret 3 (.inst 2)] (.val (u8 7)),
  -- `@memset` writes the slice's items and no byte after them.
  onBytesN "bulk.memset.len" #[tSlice, tMany] (fun p => [front 2 p, .ptr p])
    #[⟨2, tVoid, .memset (.inst 0) (cU8 7)⟩, ⟨3, tU8, .ptrElemVal (.inst 1) (cIdx 1)⟩, ret 4 (.inst 3)]
    (.val (u8 7)),
  onBytesN "bulk.memset.len.after" #[tSlice, tMany] (fun p => [front 2 p, .ptr p])
    #[⟨2, tVoid, .memset (.inst 0) (cU8 7)⟩, ⟨3, tU8, .ptrElemVal (.inst 1) (cIdx 2)⟩, ret 4 (.inst 3)]
    (.val (u8 30)),
  onBytes "bulk.memset.array" tPArr2 .ptr #[⟨1, tVoid, .memset (.inst 0) (cU8 7)⟩,
    ⟨2, tU8, .ptrElemVal (.inst 0) (cIdx 1)⟩, ret 3 (.inst 2)] (.val (u8 7)),
  onBytes "bulk.memset.undef" tSlice whole #[⟨1, tVoid, .memset (.inst 0) (.undef tU8)⟩,
    ⟨2, tU8, .sliceElemVal (.inst 0) (cIdx 0)⟩, ret 3 (.inst 2)] (.err .unspecified),
  -- A many-item pointer has no count; a value of another type has no bytes of the item type.
  onBytes "bulk.memset.many" tMany .ptr #[⟨1, tVoid, .memset (.inst 0) (cU8 7)⟩, ret 2 (cU8 0)] .stuck,
  onBytes "bulk.memset.type" tSlice whole #[⟨1, tVoid, .memset (.inst 0) (.bool true)⟩,
    ret 2 (cU8 0)] .stuck,
  copy "bulk.memcpy" false at2 (front 2) (.val (u8 20)),
  copy "bulk.memcpy.overlap" false (fun p => .slice ⟨p.elem 1 1, 2⟩) (front 2) (.err .illegal),
  copy "bulk.memcpy.len" false at2 (front 1) (.err .illegal),
  -- `@memmove` reads every byte before it writes one: `10 10 20 40`.
  copy "bulk.memmove.overlap" true (fun p => .slice ⟨p.elem 1 1, 2⟩) (front 2) (.val (u8 40)),
  -- Unequal counts are illegal for `@memmove` too.
  copy "bulk.memmove.len" true at2 (front 1) (.err .illegal),
  onBytesN "bulk.memmove.overlap.item" #[tSlice, tSlice, tMany]
    (fun p => [.slice ⟨p.elem 1 1, 2⟩, front 2 p, .ptr p])
    #[⟨3, tVoid, .memcpy true (.inst 0) (.inst 1)⟩, ⟨4, tU8, .ptrElemVal (.inst 2) (cIdx 2)⟩,
      ret 5 (.inst 4)] (.val (u8 20)),
  -- From a many-item pointer: the destination's count.
  copy "bulk.memcpy.many" false at2 .ptr (.val (u8 20)) tMany,
  onBytesN "bulk.memcpy.many.both" #[tMany, tMany] (fun p => [.ptr p, .ptr p])
    #[⟨2, tVoid, .memcpy false (.inst 0) (.inst 1)⟩, ret 3 (cU8 0)] .stuck,
  -- `@fieldParentPtr`: the field pointer back to its struct, `extern` and with no defined layout.
  good "parent.extern" (fn #[] #[⟨0, tPS, .alloc⟩, ⟨1, tPU8, .fieldPtr (.inst 0) 1⟩,
    ⟨2, tPU32, .fieldPtr (.inst 0) 2⟩, store 3 1 (cU8 9), ⟨4, tPS, .fieldParentPtr (.inst 2) 2⟩,
    ⟨5, tPU8, .fieldPtr (.inst 4) 1⟩, load 6 tU8 5, ret 7 (.inst 6)]) [] (u8 9),
  good "parent.auto" (byFields true #[⟨7, tPP, .fieldParentPtr (.inst 3) 0⟩,
    ⟨8, tPU32, .fieldPtr (.inst 7) 1⟩, load 9 tU32 8, ret 10 (.inst 9)]) [u8 0] (u32 9),
  -- Four bytes hold no `P` (eight): illegal for a struct with no defined layout, unchecked for an
  -- `extern` one.
  onBytes "parent.auto.outside" tPU32 .ptr #[⟨1, tPP, .fieldParentPtr (.inst 0) 1⟩, ret 2 (cU8 0)]
    (.err .illegal),
  onBytes "parent.extern.unchecked" tPU8 .ptr #[⟨1, tPS, .fieldParentPtr (.inst 0) 0⟩, ret 2 (cU8 0)]
    (.val (u8 0)),
  -- A slice in memory: the item pointer, then the length.
  onBytes "slice.field.len" tSlice whole (sliceField true #[load 5 tU64 4, ret 6 (.inst 5)])
    (.val (u64 4)),
  onBytes "slice.field.ptr" tSlice whole (sliceField false #[load 5 tMany 4,
    ⟨6, tU8, .ptrElemVal (.inst 5) (cIdx 2)⟩, ret 7 (.inst 6)]) (.val (u8 30)),
  onBytes "slice.make" tMany .ptr #[⟨1, tSlice, .slice (.inst 0) (cIdx 2)⟩,
    ⟨2, tU8, .sliceElemVal (.inst 1) (cIdx 1)⟩, ret 3 (.inst 2)] (.val (u8 20)),
  onBytes "slice.make.bounds" tMany .ptr #[⟨1, tSlice, .slice (.inst 0) (cIdx 2)⟩,
    ⟨2, tU8, .sliceElemVal (.inst 1) (cIdx 2)⟩, ret 3 (.inst 2)] (.err .illegal),
  onBytes "slice.array" tPArr2 .ptr #[⟨1, tSlice, .arrayToSlice (.inst 0)⟩, ⟨2, tU64, .sliceLen (.inst 1)⟩,
    ret 3 (.inst 2)] (.val (u64 2)),
  -- The slice of `*[2:0]u8` has the two items, not the sentinel.
  onBytes "slice.array.sentinel" tPArrZ .ptr #[⟨1, tSlice, .arrayToSlice (.inst 0)⟩,
    ⟨2, tU64, .sliceLen (.inst 1)⟩, ret 3 (.inst 2)] (.val (u64 2)),
  onBytes "slice.array.many" tMany .ptr #[⟨1, tSlice, .arrayToSlice (.inst 0)⟩, ret 2 (cU8 0)] .stuck]

/-! ## Tagged unions, and field pointers of `extern` and `packed` unions

`U = union(enum(u8)) { a: u32, b: u8, c }` (8 bytes: the payload at 0, the tag at 4, the payload
more aligned), `TU = union(enum(u32)) { x: u8, y: u8 }` (8 bytes: the tag at 0, the payload at 4),
`Bad`, a union whose exported size is not the compiler's rule, `UNE`, a union of a non-exhaustive
tag enum, `P2 = union(enum(u2)) { a: u8, b: u8 }` (a padded tag), `E = extern union { i: u32,
b: u8 }` and `Pk = packed union { r: u8, s: i8 }`. Their ids follow every other table's. -/

def un0 (k : Nat) : TyId := types.size + pkTypes.size + k
def unTag : TyId := un0 0
def unU : TyId := un0 1
def unPU : TyId := un0 2
def unPU32 : TyId := un0 3
def unPU8 : TyId := un0 4
def unTT : TyId := un0 5
def unTU : TyId := un0 6
def unPTU : TyId := un0 7
def unBad : TyId := un0 8
def unPBad : TyId := un0 9
def unNE : TyId := un0 10
def unUNE : TyId := un0 11
def unE : TyId := un0 12
def unPE : TyId := un0 13
def unPk : TyId := un0 14
def unPPk : TyId := un0 15
def unPI8 : TyId := un0 16
def unT2 : TyId := un0 17
def unP2 : TyId := un0 18
def unPP2 : TyId := un0 19
def unWE : TyId := un0 20
def unPUn : TyId := un0 21
def unPPUn : TyId := un0 22
def unPWE : TyId := un0 23
def unSU : TyId := un0 24
def unNib : TyId := un0 25
def unU16 : TyId := un0 26
def unH : TyId := un0 27
def unPNib : TyId := un0 28
def unHO : TyId := un0 29

def unTypes : Array Ty := #[
  .enum "UTag" tU8 true #[("a", 0), ("b", 1), ("c", 2)],
  .union "U" "auto" (some unTag) #[("a", tU32), ("b", tU8), ("c", tVoid)],
  .ptr "one" false unU, .ptr "one" false tU32, .ptr "one" false tU8,
  .enum "TTag" tU32 true #[("x", 3), ("y", 7)],
  .union "TU" "auto" (some unTT) #[("x", tU8), ("y", tU8)], .ptr "one" false unTU,
  .union "Bad" "auto" (some unTag) #[("a", tU32), ("b", tU8), ("c", tVoid)], .ptr "one" false unBad,
  .enum "NE" tU8 false #[("a", 0)], .union "UNE" "auto" (some unNE) #[("a", tU8)],
  .union "E" "extern" none #[("i", tU32), ("b", tU8)], .ptr "one" false unE,
  .union "Pk" "packed" none #[("r", tU8), ("s", tI8)], .ptr "one" false unPk, .ptr "one" false tI8,
  .enum "T2" pkU2 true #[("a", 0), ("b", 1)], .union "P2" "auto" (some unT2) #[("a", tU8), ("b", tU8)],
  .ptr "one" false unP2,
  .struct "WE" "extern" #[("lo", tU32), ("hi", tU32)],
  .union "PU" "extern" none #[("p", tPU8), ("w", unWE)], .ptr "one" false unPUn, .ptr "one" false unWE,
  .union "SU" "extern" none #[("s", tSlice)],
  .union "Nib" "packed" none #[("u", pkU4), ("t", pkI3)], .int false 16,
  .union "H" "packed" none #[("h", unU16), ("b", tU8)], .ptr "one" false unNib,
  .union "HO" "packed" none #[("h", unU16), ("o", pkO)]]

def unLayouts : Array Layout := #[
  { size := some 1, align := some 1 }, { size := some 8, align := some 4 }, ptrLayout 4, ptrLayout 4,
  ptrLayout 1, { size := some 4, align := some 4 }, { size := some 8, align := some 4 }, ptrLayout 4,
  { size := some 4, align := some 4 }, ptrLayout 4, { size := some 1, align := some 1 },
  { size := some 2, align := some 1 }, { size := some 4, align := some 4 }, ptrLayout 4,
  { size := some 1, align := some 1 }, ptrLayout 1, ptrLayout 1, { size := some 1, align := some 1 },
  { size := some 2, align := some 1 }, ptrLayout 1,
  { size := some 8, align := some 4, offsets := #[0, 4] }, { size := some 8, align := some 8 },
  ptrLayout 8, ptrLayout 4, { size := some 16, align := some 8 }, { size := some 1, align := some 1 },
  { size := some 2, align := some 2 }, { size := some 2, align := some 2 }, ptrLayout 1,
  { size := some 2, align := some 2 }]

def ufn (params : Array TyId) (body : Array Inst) : Func :=
  { fn params body with types := types ++ pkTypes ++ unTypes, layouts := layouts ++ pkLayouts ++ unLayouts }

/-- A `U` with the tag `k` and the payload `p`. -/
def uv (k : Nat) (p : Value) : Value := .ofList [u8 k, p]

/-- `p.* = u` for the argument `u`, then the body `rest` on the local `p` (a block: `rest` takes
its address). -/
def onU (t pt : TyId) (rest : Array Inst) : Func :=
  ufn #[t] (#[⟨1, pt, .alloc⟩, ⟨2, pt, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0)] ++ rest)

def unionChecks : List Check := [
  good "union.init" (ufn #[tU32] #[⟨1, unU, .unionInit 0 (.inst 0)⟩, ret 2 (.inst 1)]) [u32 7] (uv 0 (u32 7)),
  good "union.init.void" (ufn #[] #[⟨0, unU, .unionInit 2 .void⟩, ret 1 (.inst 0)]) [] (uv 2 .void),
  stuckOn "union.init.nonexhaustive" (ufn #[tU8] #[⟨1, unUNE, .unionInit 0 (.inst 0)⟩, ret 2 (.inst 1)])
    [u8 7],
  good "union.tag" (ufn #[unU] #[⟨1, unTag, .unionTag (.inst 0)⟩, ret 2 (.inst 1)]) [uv 1 (u8 9)] (u8 1),
  good "union.field.active" (ufn #[unU] #[⟨1, tU32, .structFieldVal (.inst 0) 0⟩, ret 2 (.inst 1)])
    [uv 0 (u32 7)] (u32 7),
  -- Another field than the active one: illegal behaviour (Sema checks it first with safety).
  bad "union.field.inactive" (ufn #[unU] #[⟨1, tU8, .structFieldVal (.inst 0) 1⟩, ret 2 (.inst 1)])
    [uv 0 (u32 7)] .illegal,
  stuckOn "union.field.past" (ufn #[unU] #[⟨1, tU8, .structFieldVal (.inst 0) 5⟩, ret 2 (.inst 1)])
    [uv 0 (u32 7)],
  -- An `extern` union's value is its bytes, not fields.
  stuckOn "union.arg.extern" (ufn #[unE] #[ret 1 (.inst 0)]) [.ofList [u32 1, u8 2]],
  good "union.const" (ufn #[] #[ret 0 (.unionVal unU 1 (.int tU8 5))]) [] (uv 1 (u8 5)),
  -- An argument is a named tag and a payload of its field's type.
  stuckOn "union.arg.payload" (ufn #[unU] #[ret 1 (.inst 0)]) [uv 0 (u8 7)],
  stuckOn "union.arg.tag" (ufn #[unU] #[ret 1 (.inst 0)]) [uv 3 (u8 7)],
  -- In memory: the payload at 0, the tag at 4.
  good "union.mem.round.trip" (onU unU unPU #[load 4 unU 2, ret 5 (.inst 4)])
    [uv 0 (u32 7)] (uv 0 (u32 7)),
  good "union.mem.payload" (onU unU unPU #[⟨4, unPU8, .bitcast false (.inst 2)⟩,
    load 5 tU8 4, ret 6 (.inst 5)]) [uv 1 (u8 171)] (u8 171),
  good "union.mem.tag" (onU unU unPU #[⟨4, unPU8, .ptrAdd false (.inst 2) (cIdx 4)⟩,
    load 5 tU8 4, ret 6 (.inst 5)]) [uv 1 (u8 171)] (u8 1),
  -- `set_union_tag` writes the tag and keeps the payload's bytes (byte 0 of `5 : u32`).
  good "union.set.tag" (onU unU unPU #[⟨4, tVoid, .setUnionTag (.inst 2) (.enumTag unTag 1)⟩,
    load 5 unU 2, ret 6 (.inst 5)]) [uv 0 (u32 5)] (uv 1 (u8 5)),
  good "union.fieldptr" (onU unU unPU #[⟨4, unPU32, .fieldPtr (.inst 2) 0⟩,
    load 5 tU32 4, ret 6 (.inst 5)]) [uv 0 (u32 9)] (u32 9),
  -- A field's tag is the tag enum's value of its name (`TTag`: 3 and 7).
  good "union.const.tag" (ufn #[] #[ret 0 (.unionVal unTU 1 (.int tU8 2))]) [] (.ofList [u32 7, u8 2]),
  -- The tag more aligned than the payload: the tag at 0, the payload at 4.
  good "union.fieldptr.tag.first" (onU unTU unPTU #[⟨4, unPU8, .fieldPtr (.inst 2) 1⟩,
    load 5 tU8 4, ret 6 (.inst 5)]) [.ofList [u32 7, u8 3]] (u8 3),
  good "union.set.tag.first" (onU unTU unPTU #[⟨4, tVoid, .setUnionTag (.inst 2)
    (.enumTag unTT 7)⟩, load 5 unTU 2, ret 6 (.inst 5)]) [.ofList [u32 3, u8 3]] (.ofList [u32 7, u8 3]),
  -- Bytes whose tag has no name: illegal behaviour (the tag enum's own dictionary).
  bad "union.mem.tag.unnamed" (onU unU unPU #[⟨4, unPU8, .ptrAdd false (.inst 2) (cIdx 4)⟩,
    store 5 4 (cU8 3), load 6 unU 2, ret 7 (.inst 6)]) [uv 1 (u8 9)] .illegal,
  -- An exported layout that is not the compiler's rule: no memory dictionary, no payload offset.
  stuckOn "union.mem.layout" (onU unBad unPBad #[load 4 unBad 2, ret 5 (.inst 4)])
    [uv 0 (u32 7)],
  stuckOn "union.fieldptr.layout" (ufn #[unPBad] #[⟨1, unPU32, .fieldPtr (.inst 0) 0⟩, ret 2 (cU8 0)])
    [.ptr Zig.Ptr.null],
  -- A tag with padding bits: a dictionary only where the dialect's padding rule is known.
  good "union.mem.padded.tag" { onU unP2 unPP2 #[load 4 unP2 2,
    ret 5 (.inst 4)] with dialect := llvm .v0_17_1 } [.ofList [.int false 2 1, u8 4]]
    (.ofList [.int false 2 1, u8 4]),
  stuckOn "union.mem.padded.tag.unknown" (onU unP2 unPP2
    #[load 4 unP2 2, ret 5 (.inst 4)]) [.ofList [.int false 2 1, u8 4]],
  -- Every field of an `extern` union, and of a `packed` one, is at byte 0.
  ⟨"union.extern.fieldptr", withBytes fun p => exec (ufn #[unPE] #[⟨1, unPU8, .fieldPtr (.inst 0) 1⟩,
    load 2 tU8 1, ret 3 (.inst 2)]) [.ptr p], .val (u8 10)⟩,
  ⟨"union.packed.fieldptr", withBytes fun p => exec (ufn #[unPPk] #[⟨1, unPI8, .fieldPtr (.inst 0) 1⟩,
    load 2 tI8 1, ret 3 (.inst 2)]) [.ptr (p.elem 1 3)], .val (i8 40)⟩,
  ⟨"union.packed.fieldptr.bigendian", withBytes fun p => exec { ufn #[unPPk] #[⟨1, unPI8,
    .fieldPtr (.inst 0) 1⟩, load 2 tI8 1, ret 3 (.inst 2)] with
    dialect := { llvm .v0_17_1 with endian := .big } } [.ptr p], .val (i8 10)⟩,
  -- The vestigial `set_union_tag` of an `extern` union (old AIR) does nothing.
  ⟨"union.extern.set.tag", withBytes fun p => exec (ufn #[unPE] #[⟨1, tVoid, .setUnionTag (.inst 0)
    (.enumTag unTag 1)⟩, ⟨2, unPU8, .fieldPtr (.inst 0) 1⟩, load 3 tU8 2, ret 4 (.inst 3)]) [.ptr p],
    .val (u8 10)⟩]

/-! ## `extern` and `packed` union values

A value is its bytes (`Value.bytes`). `WE = extern struct { lo: u32, hi: u32 }`, `PU = extern
union { p: *u8, w: WE }`, `SU = extern union { s: []u8 }` (no Zig type: a slice field),
`Nib = packed union { u: u4, t: i3 }` (4 bits) and `H = packed union { h: u16, b: u8 }`. -/

/-- The bytes `xs`, each defined. -/
def ib (xs : List Nat) : Value := .bytes (xs.map fun n => Zig.Byte.int (BitVec.ofNat 8 n)).toArray

def bigEndian : Dialect := { llvm .v0_17_1 with endian := .big }

/-- `u = PU{ .p = p }` in a stack local, then `u.w.lo = 0` through field pointers, then `rest`
(ids from 8) with the local's pointer at 3. -/
def puWrite (rest : Array Inst) : Func :=
  ufn #[tPU8] (#[⟨1, unPUn, .unionInit 0 (.inst 0)⟩, ⟨2, unPPUn, .alloc⟩,
    ⟨3, unPPUn, .bitcast false (.inst 2)⟩, store 4 3 (.inst 1), ⟨5, unPWE, .fieldPtr (.inst 3) 1⟩,
    ⟨6, unPU32, .fieldPtr (.inst 5) 0⟩, store 7 6 (.int tU32 0)] ++ rest)

/-- The run of `f` on the pointer to `withBytes`'s bytes, compared with `want p`. -/
def onPtrIs (name : String) (f : Func) (want : Zig.Ptr → Value) : Check :=
  ⟨name, withBytes fun p => do pure (.bool (decide ((← exec f [.ptr p]) = want p))), .val (.bool true)⟩

/-- `const p = &u` for the `extern` union `u` whose field `b` is the parameter: its other bytes are
undefined. The pointer 4 is `*const E`, or `*E` (the copy is a block). -/
def copyOfUnion (block : Bool) (rest : Array Inst) : Func :=
  let f := ufn #[tU8] (#[⟨1, unE, .unionInit 1 (.inst 0)⟩, ⟨2, unPE, .alloc⟩, store 3 2 (.inst 1),
    ⟨4, if block then unPE else un0 30, .bitcast false (.inst 2)⟩] ++ rest)
  { f with types := f.types.push (.ptr "one" true unE), layouts := f.layouts.push (ptrLayout 4) }

/-- `const p = &x` for the parameter 0 of the type `t`: the copy 1 of the pointer type `pt`, its cast 3 to a const
pointer, then `rest`. -/
def copyIn (t pt : TyId) (rest : Array Inst) : Func :=
  let f := ufn #[t] (#[⟨1, pt, .alloc⟩, store 2 1 (.inst 0), ⟨3, un0 30, .bitcast false (.inst 1)⟩] ++ rest)
  { f with types := f.types.push (.ptr "one" true t), layouts := f.layouts.push (f.layouts[pt]?.getD {}) }

/-- `p.f` for the copy of `copyIn`: the pointer 4 of the type `rt` to the field `idx`, and its `load`. -/
def copyFieldFn (t pt rt : TyId) (idx : Nat) (ft : TyId) : Func :=
  copyIn t pt #[⟨4, rt, .fieldPtr (.inst 3) idx⟩, load 5 ft 4, ret 6 (.inst 5)]

def onBig (f : Func) : Func := { f with dialect := bigEndian }

/-- Whether `copyAlloc` admits the copy 1, of the pointer type `pt`, of a struct or union. -/
def fieldClass (name : String) (f : Func) (pt : TyId) (want : Bool) : Check :=
  ⟨s!"copy.class.field.{name}", pure (.bool (copyAlloc f 1 pt)), .val (.bool want)⟩

/-- The fields of a read-only copy of a union or a `packed` struct (`Sem.copyField?`, `Sem.copyPart`). -/
def copyPartChecks : List Check :=
  let nested : Func := copyIn pkO pkPO #[⟨4, pkBpI, .fieldPtr (.inst 3) 1⟩, ⟨5, pkBpIb, .fieldPtr (.inst 4) 1⟩,
    load 6 tU8 5, ret 7 (.inst 6)]
  let o : Value := .ofList [pkInt 4 1, .ofList [pkInt 4 2, u8 20]]
  let u := copyFieldFn unU unPU unPU32 0 tU32
  let tu := copyFieldFn unTU unPTU unPU8 1 tU8
  let align (f : Func) (l : List (TyId × Nat)) : Func :=
    { f with layouts := l.foldl (fun ls (t, a) => ls.set! t (ptrLayout a)) f.layouts }
  [blocks "copy.field.union" u [uv 0 (u32 7)] (u32 7) 0,
  blocks "copy.field.union.tag.first" tu [.ofList [u32 7, u8 3]] (u8 3) 0,
  blocks "copy.field.extern" (copyFieldFn unE unPE unPU8 1 tU8) [ib [1, 2, 3, 4]] (u8 1) 0,
  blocks "copy.field.extern.big" (onBig (copyFieldFn unE unPE unPU32 0 tU32)) [ib [1, 2, 3, 4]] (u32 0x01020304) 0,
  blocks "copy.field.packed.union" (copyFieldFn unPk unPPk unPI8 1 tI8) [ib [40]] (i8 40) 0,
  -- A field at a byte of its own has a plain pointer, any other one a bit-pointer, in both byte orders.
  blocks "copy.field.packed.byte" (copyFieldFn pkW pkPW tPU8 2 tU8) [.ofList [pkInt 4 1, pkInt 4 2, u8 20]] (u8 20) 0,
  blocks "copy.field.packed.bits" (copyFieldFn pkQ pkPQ pkBpU4 2 pkU4) [pkq 5 false 10] (pkInt 4 10) 0,
  blocks "copy.field.packed.bits.big" (onBig (copyFieldFn pkQ pkPQ pkBpU4 2 pkU4)) [pkq 5 false 10] (pkInt 4 10) 0,
  blocks "copy.field.packed.nested" nested [o] (u8 20) 0,
  blocks "copy.field.packed.nested.big" (onBig nested) [o] (u8 20) 0,
  -- A field without a value has no address here: an inactive one, and one with undefined bytes.
  stuckOn "copy.field.inactive" (copyFieldFn unU unPU unPU8 1 tU8) [uv 0 (u32 7)],
  stuckOn "copy.field.undef" (copyOfUnion false #[⟨5, unPU32, .fieldPtr (.inst 4) 0⟩, load 6 tU32 5, ret 7 (.inst 6)]) [u8 7],
  -- One that is written through leaves the copy a block.
  blocks "copy.field.written" (copyIn unU unPU #[⟨4, unPU32, .fieldPtr (.inst 3) 0⟩, store 5 4 (.int tU32 5),
    load 6 tU32 4, ret 7 (.inst 6)]) [uv 0 (u32 7)] (u32 5) 1,
  fieldClass "union" u unPU true, fieldClass "bits.big" (onBig nested) pkPO true,
  -- A pointer to another type than the field's, at another bit or a stricter alignment, and a plain pointer into a
  -- `packed` struct at a big-endian target, which Sema does not make.
  fieldClass "type" (copyFieldFn unU unPU unPU8 0 tU8) unPU false,
  fieldClass "bit" (copyFieldFn pkQ pkPQ pkBpBad 2 pkU4) pkPQ false,
  fieldClass "align.base" (align u [(unPU32, 8)]) unPU false,
  fieldClass "align.offset" (align tu [(unPU8, 8), (unPTU, 8), (un0 30, 8)]) unPTU false,
  fieldClass "align.two" (align tu [(unPU8, 4)]) unPTU true,
  fieldClass "byte.big" (onBig (copyFieldFn pkW pkPW tPU8 2 tU8)) pkPW false,
  -- A register local has no such parts: a `store` to a field of a union writes its other bytes too.
  ⟨"reg.class.field.union", pure (.bool (regAlloc (ufn #[unU] #[⟨1, unPU, .alloc⟩, store 2 1 (.inst 0),
    ⟨3, unPU32, .fieldPtr (.inst 1) 0⟩, load 4 tU32 3, ret 5 (.inst 4)]) 1 unPU)), .val (.bool false)⟩]

def rawUnionChecks : List Check := copyPartChecks ++ [
  -- A read-only copy keeps the undefined bytes of its value, as a block does.
  blocks "copy.union.undef" (copyOfUnion false #[load 5 unE 4, ret 6 (.inst 5)]) [u8 7]
    (.bytes #[.int 7, .undef, .undef, .undef]) 0,
  blocks "copy.block.union.undef" (copyOfUnion true #[load 5 unE 4, ret 6 (.inst 5)]) [u8 7]
    (.bytes #[.int 7, .undef, .undef, .undef]) 1,
  bad "copy.union.undef.field" (copyOfUnion false #[load 5 unE 4, ⟨6, tU32, .structFieldVal (.inst 5) 0⟩,
    ret 7 (.inst 6)]) [u8 7] .unspecified,
  -- `extern`: `union_init` writes the field's bytes, the rest undefined.
  good "union.extern.init" (ufn #[tU32] #[⟨1, unE, .unionInit 0 (.inst 0)⟩, ret 2 (.inst 1)]) [u32 7]
    (ib [7, 0, 0, 0]),
  good "union.extern.init.short" (ufn #[tU8] #[⟨1, unE, .unionInit 1 (.inst 0)⟩, ret 2 (.inst 1)])
    [u8 7] (.bytes #[.int 7, .undef, .undef, .undef]),
  stuckOn "union.extern.init.mistyped" (ufn #[tU8] #[⟨1, unE, .unionInit 0 (.inst 0)⟩, ret 2 (.inst 1)])
    [u8 7],
  good "union.extern.const" (ufn #[] #[ret 0 (.unionVal unE 0 (.int tU32 7))]) [] (ib [7, 0, 0, 0]),
  -- A field read decodes the first bytes; an undefined one is `.unspecified`, never a value.
  good "union.extern.field" (ufn #[unE] #[⟨1, tU32, .structFieldVal (.inst 0) 0⟩, ret 2 (.inst 1)])
    [ib [1, 2, 3, 4]] (u32 0x04030201),
  good "union.extern.field.byte" (ufn #[unE] #[⟨1, tU8, .structFieldVal (.inst 0) 1⟩, ret 2 (.inst 1)])
    [ib [1, 2, 3, 4]] (u8 1),
  bad "union.extern.field.undef" (ufn #[tU8] #[⟨1, unE, .unionInit 1 (.inst 0)⟩,
    ⟨2, tU32, .structFieldVal (.inst 1) 0⟩, ret 3 (.inst 2)]) [u8 7] .unspecified,
  -- An argument is as many bytes as the union's size.
  good "union.extern.arg" (ufn #[unE] #[ret 1 (.inst 0)]) [ib [1, 2, 3, 4]] (ib [1, 2, 3, 4]),
  stuckOn "union.extern.arg.size" (ufn #[unE] #[ret 1 (.inst 0)]) [ib [1, 2]],
  -- In memory the bytes as they are; a field write keeps the other bytes.
  good "union.extern.mem.round.trip" (onU unE unPE #[load 4 unE 2, ret 5 (.inst 4)]) [ib [1, 2, 3, 4]]
    (ib [1, 2, 3, 4]),
  good "union.extern.mem.write.keeps" (onU unE unPE #[⟨4, unPU8, .fieldPtr (.inst 2) 1⟩,
    store 5 4 (cU8 9), load 6 unE 2, ret 7 (.inst 6)]) [ib [1, 2, 3, 4]] (ib [9, 2, 3, 4]),
  good "union.extern.mem.bigendian" { onU unE unPE #[load 4 unE 2, ret 5 (.inst 4)] with
    dialect := bigEndian } [ib [1, 2, 3, 4]] (ib [1, 2, 3, 4]),
  -- A pointer's bytes: a field read of the pointer reads it back.
  onPtrIs "union.extern.ptr" (ufn #[tPU8] #[⟨1, unPUn, .unionInit 0 (.inst 0)⟩,
    ⟨2, tPU8, .structFieldVal (.inst 1) 0⟩, ret 3 (.inst 2)]) .ptr,
  -- `u.w.lo = 0` over a pointer keeps the pointer's other bytes (`Emit.lean`'s field write once
  -- made them 0), and `u.w` read as integers is `.unspecified`, never `hi == 0`.
  onPtrIs "union.extern.ptr.write.keeps" (puWrite #[load 8 unPUn 3, ret 9 (.inst 8)]) fun p =>
    .bytes #[.int 0, .int 0, .int 0, .int 0, .ptrFrag p 4, .ptrFrag p 5, .ptrFrag p 6, .ptrFrag p 7],
  ⟨"union.extern.ptr.write.hi", withBytes fun p => exec (puWrite #[load 8 unPUn 3,
    ⟨9, unWE, .structFieldVal (.inst 8) 1⟩, ⟨10, tU32, .structFieldVal (.inst 9) 1⟩, ret 11 (.inst 10)])
    [.ptr p], .err .unspecified⟩,
  -- A field with a slice (no Zig type), and a field at a target without the memory dictionaries (32-bit
  -- pointers at big endian): stuck.
  ⟨"union.extern.slice", withBytes fun p => exec (ufn #[tSlice] #[⟨1, unSU, .unionInit 0 (.inst 0)⟩,
    ret 2 (.inst 1)]) [whole p], .stuck⟩,
  stuckOn "union.extern.field.be32" { ufn #[unE] #[⟨1, tU32, .structFieldVal (.inst 0) 0⟩,
    ret 2 (.inst 1)] with dialect := { bigEndian with ptrBytes := 4 } } [ib [1, 2, 3, 4]],
  -- A field is read at the target's byte order: `0x01020304`.
  good "union.extern.field.bigendian" { ufn #[unE] #[⟨1, tU32, .structFieldVal (.inst 0) 0⟩,
    ret 2 (.inst 1)] with dialect := bigEndian } [ib [1, 2, 3, 4]] (u32 0x01020304),
  -- `packed`: every field is the low bits of the backing integer.
  good "union.packed.init" (ufn #[pkU4] #[⟨1, unNib, .unionInit 0 (.inst 0)⟩, ret 2 (.inst 1)])
    [pkInt 4 5] (.bytes #[.part 4 5]),
  good "union.packed.const" (ufn #[] #[ret 0 (.unionVal unNib 0 (.int pkU4 5))]) [] (.bytes #[.part 4 5]),
  good "union.packed.const.bits" (ufn #[] #[ret 0 (.int unNib 9)]) [] (.bytes #[.part 4 9]),
  good "union.packed.field" (ufn #[unNib] #[⟨1, pkU4, .structFieldVal (.inst 0) 0⟩, ret 2 (.inst 1)])
    [ib [0xA5]] (pkInt 4 5),
  good "union.packed.field.signed" (ufn #[unNib] #[⟨1, pkI3, .structFieldVal (.inst 0) 1⟩,
    ret 2 (.inst 1)]) [ib [0xA5]] (.int true 3 (BitVec.ofInt 3 (-3))),
  bad "union.packed.field.undef" (ufn #[pkI3] #[⟨1, unNib, .unionInit 1 (.inst 0)⟩,
    ⟨2, pkU4, .structFieldVal (.inst 1) 0⟩, ret 3 (.inst 2)]) [.int true 3 1] .unspecified,
  good "union.packed.bitcast.to.int" (ufn #[unNib] #[⟨1, pkU4, .bitcast false (.inst 0)⟩, ret 2 (.inst 1)])
    [ib [0x35]] (pkInt 4 5),
  good "union.packed.bitcast.from.int" (ufn #[pkU4] #[⟨1, unNib, .bitcast false (.inst 0)⟩,
    ret 2 (.inst 1)]) [pkInt 4 9] (.bytes #[.part 4 9]),
  good "union.packed.eq" (ufn #[unNib, unNib] #[⟨2, tBool, .cmp .eq (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)])
    [ib [0x15], ib [0x25]] (.bool true),
  bad "union.packed.eq.undef" (ufn #[unNib, unNib] #[⟨2, tBool, .cmp .eq (.inst 0) (.inst 1)⟩,
    ret 3 (.inst 2)]) [.bytes #[.part 3 1], ib [1]] .unspecified,
  good "union.packed.mem.round.trip" (onU unNib unPNib #[load 4 unNib 2, ret 5 (.inst 4)])
    [.bytes #[.part 4 5]] (.bytes #[.part 4 5]),
  -- A store writes the union's bits, not the padding of the bytes it was loaded from.
  good "union.packed.mem.copy.padding" (onU unNib unPNib #[load 4 unNib 2, ret 5 (.inst 4)])
    [ib [0xA5]] (.bytes #[.part 4 5]),
  -- A field's bits are the backing integer's lowest, its first byte little-endian. At big endian every field
  -- has the integer's width; a narrower one has no place there (`checkBigEndian` rejects it).
  good "union.packed.field.little" (ufn #[unH] #[⟨1, tU8, .structFieldVal (.inst 0) 1⟩, ret 2 (.inst 1)])
    [ib [0x12, 0x34]] (u8 0x12),
  good "union.packed.field.big" { ufn #[unHO] #[⟨1, unU16, .structFieldVal (.inst 0) 0⟩, ret 2 (.inst 1)]
    with dialect := bigEndian } [ib [0x12, 0x34]] (pkInt 16 0x1234),
  good "union.packed.init.big" { ufn #[unU16] #[⟨1, unHO, .unionInit 0 (.inst 0)⟩, ret 2 (.inst 1)]
    with dialect := bigEndian } [pkInt 16 0x1234] (ib [0x12, 0x34]),
  stuckOn "union.packed.field.big.narrow" { ufn #[unH] #[⟨1, tU8, .structFieldVal (.inst 0) 1⟩, ret 2 (.inst 1)]
    with dialect := bigEndian } [ib [0x12, 0x34]]]

/-! ## Pointer optionals and optionals in memory -/

/-- A memory local of the optional type `t` (pointer type `pt`), stored the instruction `v`; then
`rest` (ids from 5) with the local's pointer at 3. -/
def optLocal (t pt : TyId) (v : Val) (rest : Array Inst) : Array Inst :=
  #[⟨2, pt, .alloc⟩, ⟨3, pt, .bitcast false (.inst 2)⟩, store 4 3 v] ++ rest

def optPtrChecks : List Check := [
  good "opt.ptr.null" (un tOptP tBool .isNull) [.optNone] (.bool true),
  good "opt.slice.null" (un tOptSl tBool .isNull) [.optNone] (.bool true),
  -- An `undefined` pointer may or may not be null: the test makes no claim.
  bad "opt.ptr.undef.null" (un tOptP tBool .isNull) [.optSome (.ptr ⟨none, -1⟩)] .unspecified,
  bad "opt.ptr.undef.nonnull" (un tOptP tBool .isNonNull) [.optSome (.ptr ⟨none, -1⟩)] .unspecified,
  bad "opt.slice.undef.null" (un tOptSl tBool .isNull) [.optSome (.slice ⟨⟨none, -1⟩, 0⟩)] .unspecified,
  -- `*u8` wrapped, unwrapped, and its byte read.
  onBytes "opt.ptr.payload" tPU8 .ptr #[⟨1, tOptP, .wrapOptional (.inst 0)⟩,
    ⟨2, tPU8, .optPayload (.inst 1)⟩, load 3 tU8 2, ret 4 (.inst 3)] (.val (u8 10)),
  -- `*u8 → ?*u8` is the pointer, non-null.
  onBytes "opt.ptr.cast" tPU8 .ptr #[⟨1, tOptP, .bitcast false (.inst 0)⟩,
    ⟨2, tBool, .isNonNull (.inst 1)⟩, ret 3 (.inst 2)] (.val (.bool true)),
  -- `?*u8` in memory: null is address 0, a pointer is non-null.
  good "mem.optptr.isnull" (fn #[tOptP] (optLocal tOptP tPOptP (.inst 0)
    #[⟨5, tBool, .isNullPtr true (.inst 3)⟩, ret 6 (.inst 5)])) [.optNone] (.bool true),
  onBytes "mem.optptr.isnull.some" tPU8 .ptr (#[⟨1, tOptP, .wrapOptional (.inst 0)⟩] ++
    optLocal tOptP tPOptP (.inst 1) #[⟨5, tBool, .isNullPtr true (.inst 3)⟩, ret 6 (.inst 5)])
    (.val (.bool false)),
  onBytes "mem.optslice.isnull.some" tSlice whole (#[⟨1, tOptSl, .wrapOptional (.inst 0)⟩] ++
    optLocal tOptSl tPOptSl (.inst 1) #[⟨5, tBool, .isNullPtr false (.inst 3)⟩, ret 6 (.inst 5)])
    (.val (.bool true)),
  -- The payload pointer of `?*u8` is the optional's own: storing through it makes it non-null.
  onBytes "mem.optptr.set" tPU8 .ptr #[⟨2, tPOptP, .alloc⟩, ⟨3, tPOptP, .bitcast false (.inst 2)⟩,
    ⟨4, tPPU8, .optPayloadPtr true (.inst 3)⟩, store 5 4 (.inst 0), load 6 tOptP 3,
    ⟨7, tBool, .isNonNull (.inst 6)⟩, ret 8 (.inst 7)] (.val (.bool true)),
  -- `?u8` in memory: the flag byte after the payload.
  good "mem.opt.isnull" (fn #[tOpt] (optLocal tOpt tPOpt (.inst 0)
    #[⟨5, tBool, .isNullPtr false (.inst 3)⟩, ret 6 (.inst 5)])) [.optSome (u8 7)] (.bool true),
  good "mem.opt.isnull.none" (fn #[tOpt] (optLocal tOpt tPOpt (.inst 0)
    #[⟨5, tBool, .isNullPtr false (.inst 3)⟩, ret 6 (.inst 5)])) [.optNone] (.bool false),
  good "mem.opt.payload.ptr" (fn #[tOpt] (optLocal tOpt tPOpt (.inst 0)
    #[⟨5, tPU8, .optPayloadPtr false (.inst 3)⟩, load 6 tU8 5, ret 7 (.inst 6)])) [.optSome (u8 7)] (u8 7),
  -- `optional_payload_ptr_set` sets the flag: the payload stored through it makes `?u8` a value.
  good "mem.opt.payload.set" (fn #[] #[⟨2, tPOpt, .alloc⟩, ⟨3, tPOpt, .bitcast false (.inst 2)⟩,
    ⟨4, tPU8, .optPayloadPtr true (.inst 3)⟩, store 5 4 (cU8 9), load 6 tOpt 3, ret 7 (.inst 6)]) []
    (.optSome (u8 9))]

/-! ## Errors and error unions in memory

`E = error{A, B}` with 16-bit codes. An error code has no integer value in the model (its bytes are
the name's fragments), so a byte read of a code is `.unspecified`. -/

/-- Store the argument (type `t`, pointer type `pt`) in a block (instruction 2 is its address), then
`rest` (ids from 4). -/
def errLocal (t pt : TyId) (rest : Array Inst) : Func := aggLocal t pt (#[store 3 2 (.inst 0)] ++ rest)

/-- The same block with only its payload stored: byte `off`, of type `pay` (pointer type `ppay`), and
an undefined error code. -/
def errPayloadOnly (pt ppay : TyId) (off : Int) (v : Val) (rest : Array Inst) : Func :=
  fn #[] (#[⟨1, pt, .alloc⟩, ⟨2, pt, .bitcast false (.inst 1)⟩, ⟨3, tMany, .bitcast false (.inst 2)⟩,
    ⟨4, tMany, .ptrAdd false (.inst 3) (cIdx off)⟩, ⟨5, ppay, .bitcast true (.inst 4)⟩, store 6 5 v] ++ rest)

/-- `try p` of the pointer 2: the payload pointer's byte, or 99 from the error body. -/
def tryPtr (id : InstId) : Array Inst :=
  #[⟨id, tPU8, .tryPtr (.inst 2) #[ret (id + 1) (cU8 99)]⟩, load (id + 2) tU8 id, ret (id + 3) (.inst (id + 2))]

/-- An error width with padding bits (10 bits, two bytes) under the LLVM backend of version `v`. -/
def paddedErr (v : ZigVersion) (f : Func) : Func := { f with dialect := { llvm v with errorSetBits := 10 } }

def errMemChecks : List Check := [
  good "mem.err.ok" (roundTrip tEU tPEU) [.errOk (u8 7)] (.errOk (u8 7)),
  good "mem.err.err" (roundTrip tEU tPEU) [.errErr "B"] (.errErr "B"),
  good "mem.err.any" (roundTrip tAnyU tPAnyU) [.errErr "Other"] (.errErr "Other"),
  good "mem.err.void" (roundTrip tEUV tPEUV) [.errOk .void] (.errOk .void),
  good "mem.err.void.err" (roundTrip tEUV tPEUV) [.errErr "A"] (.errErr "A"),
  good "mem.err.payload.first" (roundTrip tEU32 tPEU32) [.errOk (u32 9)] (.errOk (u32 9)),
  bad "mem.err.undefined" (aggLocal tEU tPEU #[load 3 tEU 2, ret 4 (.inst 3)]) [.errErr "A"] .unspecified,
  -- The payload of `E!u8` comes after the code (byte 2), that of `E!u32` before it.
  good "mem.err.payload.offset" (errLocal tEU tPEU #[⟨4, tMany, .bitcast false (.inst 2)⟩,
    ⟨5, tU8, .ptrElemVal (.inst 4) (cIdx 2)⟩, ret 6 (.inst 5)]) [.errOk (u8 7)] (u8 7),
  -- The code of no error is 0; an error's code is a number the model does not know.
  good "mem.err.code.zero" (errLocal tEU tPEU #[⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4,
    ret 6 (.inst 5)]) [.errOk (u8 7)] (u8 0),
  bad "mem.err.code.byte" (errLocal tEU tPEU #[⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4,
    ret 6 (.inst 5)]) [.errErr "A"] .unspecified,
  good "mem.errset" (roundTrip tSet tPSet) [.errName "A"] (.errName "A"),
  -- `anyerror` has no dictionary on its own, an error union whose layout is not the export's none.
  stuckOn "mem.errset.any" (roundTrip tAny tPAny) [.errName "A"],
  stuckOn "mem.err.layout" (roundTrip tEUBad tPEUBad) [.errErr "A"],
  good "mem.err.struct" (roundTrip tBox tPBox) [two (.errName "A") (.errErr "B")]
    (two (.errName "A") (.errErr "B")),
  good "mem.err.agg.const" (aggLocal tU8 tPBox #[store 3 2 (.agg tBox #[.err tSet "A", .errUnionOk tEU (cU8 7)]),
    load 4 tBox 2, ret 5 (.inst 4)]) [u8 0] (two (.errName "A") (.errOk (u8 7))),
  good "mem.err.agg.const.err" (aggLocal tU8 tPBox
    #[store 3 2 (.agg tBox #[.err tSet "A", .errUnionErr tEU "B"]), load 4 tBox 2, ret 5 (.inst 4)]) [u8 0]
    (two (.errName "A") (.errErr "B")),
  stuckOn "mem.err.agg.const.unknown" (fn #[] #[ret 0 (.agg tBox #[.err tSet "A", .errUnionErr tEU "Z"])]) [],
  -- Reading the code of `anyerror`'s "Other" as an `E!u8`: outside the declared set.
  bad "mem.err.outside" (errLocal tAnyU tPAnyU #[⟨4, tPEU, .bitcast false (.inst 2)⟩, load 5 tEU 4,
    ret 6 (.inst 5)]) [.errErr "Other"] .unspecified,
  -- `is_err_ptr` and the unwraps read only the code.
  good "err.ptr.iserr.err" (errLocal tEU tPEU #[⟨4, tBool, .isErrPtr true (.inst 2)⟩, ret 5 (.inst 4)])
    [.errErr "A"] (.bool true),
  good "err.ptr.iserr.ok" (errLocal tEU tPEU #[⟨4, tBool, .isErrPtr true (.inst 2)⟩, ret 5 (.inst 4)])
    [.errOk (u8 7)] (.bool false),
  good "err.ptr.isnonerr" (errLocal tEU tPEU #[⟨4, tBool, .isErrPtr false (.inst 2)⟩, ret 5 (.inst 4)])
    [.errErr "A"] (.bool false),
  good "err.ptr.iserr.any" (errLocal tAnyU tPAnyU #[⟨4, tBool, .isErrPtr true (.inst 2)⟩, ret 5 (.inst 4)])
    [.errErr "Other"] (.bool true),
  bad "err.ptr.iserr.undefined" (aggLocal tEU tPEU #[⟨3, tBool, .isErrPtr true (.inst 2)⟩, ret 4 (.inst 3)])
    [.errErr "A"] .unspecified,
  bad "err.ptr.iserr.outside" (errLocal tAnyU tPAnyU #[⟨4, tPEU, .bitcast false (.inst 2)⟩,
    ⟨5, tBool, .isErrPtr true (.inst 4)⟩, ret 6 (.inst 5)]) [.errErr "Other"] .unspecified,
  good "err.ptr.code" (errLocal tEU tPEU #[⟨4, tSet, .errCodePtr (.inst 2)⟩, ret 5 (.inst 4)])
    [.errErr "B"] (.errName "B"),
  bad "err.ptr.code.ok" (errLocal tEU tPEU #[⟨4, tSet, .errCodePtr (.inst 2)⟩, ret 5 (.inst 4)])
    [.errOk (u8 7)] .unspecified,
  bad "err.ptr.code.outside" (errLocal tAnyU tPAnyU #[⟨4, tPEU, .bitcast false (.inst 2)⟩,
    ⟨5, tSet, .errCodePtr (.inst 4)⟩, ret 6 (.inst 5)]) [.errErr "Other"] .unspecified,
  good "err.ptr.payload" (errLocal tEU tPEU #[⟨4, tPU8, .errPayloadPtr false (.inst 2)⟩, load 5 tU8 4,
    ret 6 (.inst 5)]) [.errOk (u8 7)] (u8 7),
  good "err.ptr.payload.first" (errLocal tEU32 tPEU32 #[⟨4, tPU32, .errPayloadPtr false (.inst 2)⟩,
    load 5 tU32 4, ret 6 (.inst 5)]) [.errOk (u32 9)] (u32 9),
  stuckOn "err.ptr.payload.type" (errLocal tEU tPEU #[⟨4, tU8, .errPayloadPtr false (.inst 2)⟩, ret 5 (cU8 0)])
    [.errOk (u8 7)],
  -- `errunion_payload_ptr_set` clears the code: the payload stored through it makes `E!u8` a value.
  good "err.ptr.payload.set" (errLocal tEU tPEU #[⟨4, tPU8, .errPayloadPtr true (.inst 2)⟩, store 5 4 (cU8 9),
    load 6 tEU 2, ret 7 (.inst 6)]) [.errErr "A"] (.errOk (u8 9)),
  good "err.ptr.payload.keeps" (errLocal tEU tPEU #[⟨4, tPU8, .errPayloadPtr false (.inst 2)⟩,
    store 5 4 (cU8 9), load 6 tEU 2, ret 7 (.inst 6)]) [.errErr "A"] (.errErr "A"),
  -- `try_ptr`: the payload's address, or the error body.
  good "err.ptr.try.ok" (errLocal tEU tPEU (tryPtr 4)) [.errOk (u8 7)] (u8 7),
  good "err.ptr.try.err" (errLocal tEU tPEU (tryPtr 4)) [.errErr "A"] (u8 99),
  good "err.ptr.try.any" (errLocal tAnyU tPAnyU (tryPtr 4)) [.errErr "Other"] (u8 99),
  bad "err.ptr.try.undefined" (errPayloadOnly tPEU tPU8 2 (cU8 7) (tryPtr 7)) [] .unspecified,
  -- `?E` is the code alone: 0 is null. It has no flag byte.
  good "mem.opterr.some" (roundTrip tOptE tPOptE) [.optSome (.errName "A")] (.optSome (.errName "A")),
  good "mem.opterr.none" (roundTrip tOptE tPOptE) [.optNone] .optNone,
  good "mem.opterr.isnull" (errLocal tOptE tPOptE #[⟨4, tBool, .isNullPtr true (.inst 2)⟩, ret 5 (.inst 4)])
    [.optNone] (.bool true),
  good "mem.opterr.isnull.some" (errLocal tOptE tPOptE #[⟨4, tBool, .isNullPtr true (.inst 2)⟩,
    ret 5 (.inst 4)]) [.optSome (.errName "A")] (.bool false),
  good "mem.opterr.set" (aggLocal tOptE tPOptE #[⟨3, tPSet, .optPayloadPtr true (.inst 2)⟩,
    store 4 3 (.err tSet "B"), load 5 tOptE 2, ret 6 (.inst 5)]) [.optNone] (.optSome (.errName "B")),
  -- Zig 0.17's LLVM backend with a padded error width: `?E` and `E!void` have no meaning, an `E!u8`
  -- and 0.16's `?E` keep theirs.
  stuckOn "mem.opterr.padded" (paddedErr .v0_17_1 (roundTrip tOptE tPOptE)) [.optNone],
  stuckOn "mem.err.void.padded" (paddedErr .v0_17_1 (roundTrip tEUV tPEUV)) [.errErr "A"],
  good "mem.err.padded" (paddedErr .v0_17_1 (roundTrip tEU tPEU)) [.errErr "A"] (.errErr "A"),
  good "mem.opterr.padded.old" (paddedErr .v0_16_0 (roundTrip tOptE tPOptE)) [.optNone] .optNone,
  -- A register local holds each of these types.
  good "mem.err.cell" (fn #[tEU] #[⟨1, tPEU, .alloc⟩, store 2 1 (.inst 0), load 3 tEU 1, ret 4 (.inst 3)])
    [.errErr "A"] (.errErr "A"),
  good "mem.errset.cell" (fn #[tSet] #[⟨1, tPSet, .alloc⟩, store 2 1 (.inst 0), load 3 tSet 1,
    ret 4 (.inst 3)]) [.errName "A"] (.errName "A"),
  stuckOn "mem.errset.cell.type" (fn #[tAny] #[⟨1, tPSet, .alloc⟩, store 2 1 (.inst 0), load 3 tSet 1,
    ret 4 (.inst 3)]) [.errName "Other"],
  good "mem.opt.cell" (fn #[tOpt] #[⟨1, tPOpt, .alloc⟩, store 2 1 (.inst 0), load 3 tOpt 1, ret 4 (.inst 3)])
    [.optSome (u8 7)] (.optSome (u8 7))]

/-! ## Vectors: lane by lane, the vector arms, and vectors in memory -/

def vU8 (xs : List Nat) : Value := .ofList (xs.map u8)
def vI8 (xs : List Int) : Value := .ofList (xs.map i8)
def vU32 (xs : List Nat) : Value := .ofList (xs.map u32)
def vB (xs : List Bool) : Value := .ofList (xs.map .bool)

/-- `f(a, b) = shuffle(a, b, mask)` of two `@Vector(4, u8)`. -/
def shuffle2 (mask : Array ShuffleLane) : Func :=
  fn #[tV4U8, tV4U8] #[⟨2, tV4U8, .shuffle (.inst 0) (some (.inst 1)) mask⟩, ret 3 (.inst 2)]

def vS32 (xs : List Nat) : Value := .ofList (xs.map s32)
def vD (xs : List Value) : Value := .ofList xs

/-- `f32` `1`, `2`, `3`, `±2²⁴`, a quiet and a signaling NaN. -/
def s1 := 0x3F800000
def s2 := 0x40000000
def s3 := 0x40400000
def sBig := 0x4B800000
def sBigNeg := 0xCB800000
def sNaN := 0x7FC00000
def sNaNs := 0x7FA00000

/-- An `f80` unnormal and `f80` `1`. -/
def f80Unnormal := fv .f80 0x3FFF0000000000000000
def f80One := fv .f80 0x3FFF8000000000000000

/-- Float lanes: each lane is the scalar float arm's, and `@reduce` rounds at each step, from lane 0. -/
def floatVecChecks : List Check := [
  good "vec.float.add" (bin tV2F32 tV2F32 (.arith .add .checked)) [vS32 [s1, s2], vS32 [s1, s1]] (vS32 [s2, s3]),
  good "vec.float.div" (bin tV2F32 tV2F32 .divFloat) [vS32 [s3, s1], vS32 [s2, 0]] (vS32 [0x3FC00000, 0x7F800000]),
  good "vec.float.sqrt" (un tV2F32 tV2F32 .sqrt) [vS32 [0x40800000, s1]] (vS32 [s2, s1]),
  good "vec.float.neg" (un tV2F32 tV2F32 .neg) [vS32 [s1, 0]] (vS32 [0xBF800000, 0x80000000]),
  good "vec.float.max" (bin tV2F32 tV2F32 (.minMax true)) [vS32 [s1, sNaN], vS32 [s2, s1]] (vS32 [s2, s1]),
  bad "vec.float.max.zeros" (bin tV2F32 tV2F32 (.minMax true)) [vS32 [s1, 0], vS32 [s2, 0x80000000]] .unspecified,
  good "vec.float.muladd" (mulAdd tV2F64) [vD [d1, d 0x3FF0000000400000], vD [d2, d 0x3FF0000000400000],
    vD [d1, d 0xBFF0000000800000]] (vD [d3, d 0x3C30000000000000]),
  good "vec.float.cmp" (bin tV2F32 tV2B (.cmp .lt)) [vS32 [s1, sNaN], vS32 [s2, s1]] (vB [true, false]),
  good "vec.float.div.exact.checked" vecDivExactSafe [vD [d 0x4018000000000000, d2], vD [d3, d2]] (vD [d2, d1]),
  bad "vec.float.div.exact.checked.inexact" vecDivExactSafe [vD [d 0x4018000000000000, d3], vD [d3, d2]] .illegal,
  bad "vec.float.div.exact.checked.nan" vecDivExactSafe [vD [d1, d 0], vD [d1, d 0]] .panic,
  good "vec.float.conv" (un tV2F32 tV2F64 .floatConv) [vS32 [s1, 0x3FC00000]] (vD [d1, dHalf3]),
  good "vec.float.of.int" (un tV2I8 tV2F64 .floatFromInt) [vI8 [2, -1]] (vD [d2, d 0xBFF0000000000000]),
  good "vec.float.to.int" (un tV2F64 tV2I8 (.intFromFloat true)) [vD [d3, d 0xC004000000000000]] (vI8 [3, -2]),
  -- The first lane that fails gives the error: lane 1's NaN comes after lane 0's overflow.
  bad "vec.float.to.int.first" (un tV2F64 tV2I8 (.intFromFloat true)) [vD [d 0x4072C00000000000, dNaN]] .overflow,
  stuckOn "vec.float.format" (bin tV2F32 tV2F64 (.arith .add .checked)) [vS32 [s1, s1], vS32 [s1, s1]],
  good "vec.float.splat" (fn #[] #[⟨0, tV2F32, .splat (.float tF32 s1)⟩, ret 1 (.inst 0)]) [] (vS32 [s1, s1]),
  good "vec.float.select" (fn #[tV2B, tV2F32, tV2F32] #[⟨3, tV2F32, .select (.inst 0) (.inst 1) (.inst 2)⟩,
    ret 4 (.inst 3)]) [vB [false, true], vS32 [s1, s2], vS32 [s3, sBig]] (vS32 [s3, s2]),
  good "vec.float.shuffle" (un tV3F32 tV2F32 fun a => .shuffle a none #[.a 2, .value (.float tF32 s2)])
    [vS32 [s1, s2, s3]] (vS32 [s3, s2]),
  good "vec.float.item" (un tV3F32 tF32 (.arrayElemVal · (cIdx 1))) [vS32 [s1, s2, s3]] (s32 s2),
  good "vec.float.fromArray" (un tArrF32 tV2F32 .arrayToVector) [vS32 [s1, s2]] (vS32 [s1, s2]),
  -- `(1 + 2²⁴) - 2²⁴` is 0 in `f32`, where the other order gives 1.
  good "vec.float.reduce.add" (un tV3F32 tF32 (.reduce .add)) [vS32 [s1, sBig, sBigNeg]] (s32 0),
  good "vec.float.reduce.mul" (un tV3F32 tF32 (.reduce .mul)) [vS32 [s2, s3, 0x40800000]] (s32 0x41C00000),
  good "vec.float.reduce.min" (un tV3F32 tF32 (.reduce .min)) [vS32 [sNaN, s3, s2]] (s32 s2),
  good "vec.float.reduce.max" (un tV3F32 tF32 (.reduce .max)) [vS32 [s3, sNaN, s2]] (s32 s3),
  bad "vec.float.reduce.max.zeros" (un tV3F32 tF32 (.reduce .max)) [vS32 [0, 0x80000000, s1]] .unspecified,
  bad "vec.float.reduce.min.signaling" (un tV3F32 tF32 (.reduce .min)) [vS32 [s1, s2, sNaNs]] .unspecified,
  stuckOn "vec.float.reduce.and" (un tV3F32 tF32 (.reduce .and)) [vS32 [s1, s1, s1]],
  -- On aarch64 every `f80` lane is checked, and a multiplication has a value where its routes agree.
  good "vec.float.reduce.f80" (un tV2F80 tF80 (.reduce .add)) [vD [f80One, f80Unnormal]]
    (fv .f80 0x7FFFC000000000000000),
  bad "vec.float.reduce.f80.aarch64" (withDialect aarch64 (un tV2F80 tF80 (.reduce .add)))
    [vD [f80One, f80Unnormal]] .unspecified,
  bad "vec.float.reduce.routes" (withDialect (rtAt .v0_17_1) (un tV2F128 tF128 (.reduce .mul)))
    [vD [f128X31, f128X31]] .unspecified,
  good "vec.float.reduce.routes.agree" (withDialect (rtAt .v0_17_1) (un tV2F128 tF128 (.reduce .mul)))
    [vD [f128Two, f128Two]] (fv .f128 0x40010000000000000000000000000000)]

def vecChecks : List Check := floatVecChecks ++ [
  -- A lane is an integer, a float or a `bool` (`Sem.vecLane`): a vector of any other lane kind is no
  -- value, even where the scalar arms take that kind (an enum, a pointer).
  stuckOn "vec.lane.enum" (bin tV4L tV4B (.cmp .eq))
    [.ofList [u8 0, u8 1, u8 2, u8 0], .ofList [u8 0, u8 0, u8 2, u8 1]],
  stuckOn "vec.lane.ptr" (fn #[tV2P] #[⟨1, tV2P, .shuffle (.inst 0) none #[.a 1, .a 0]⟩, ret 2 (.inst 1)])
    [.ofList [.ptr ⟨none, 1⟩, .ptr ⟨none, 2⟩]],
  -- Lane by lane, lane 0 first: each lane is the scalar arm's.
  good "vec.add.wrap" (bin tV4U8 tV4U8 (.arith .add .wrap)) [vU8 [200, 1, 2, 3], vU8 [100, 1, 1, 1]]
    (vU8 [44, 2, 3, 4]),
  good "vec.add.checked" (bin tV4U8 tV4U8 (.arith .add .checked)) [vU8 [1, 2, 3, 4], vU8 [1, 1, 1, 1]]
    (vU8 [2, 3, 4, 5]),
  bad "vec.add.checked.overflow" (bin tV4U8 tV4U8 (.arith .add .checked))
    [vU8 [1, 2, 200, 3], vU8 [1, 1, 100, 1]] .overflow,
  good "vec.sub.sat" (bin tV4U8 tV4U8 (.arith .sub .sat)) [vU8 [3, 5, 0, 9], vU8 [5, 3, 1, 9]]
    (vU8 [0, 2, 0, 0]),
  good "vec.add.signed.sat" (bin tV4I8 tV4I8 (.arith .add .sat)) [vI8 [100, -100, 1, 0],
    vI8 [100, -100, 1, 0]] (vI8 [127, -128, 2, 0]),
  good "vec.div.trunc" (bin tV4I8 tV4I8 (.div .divTrunc)) [vI8 [7, -7, 6, 1], vI8 [2, 2, 3, 1]]
    (vI8 [3, -3, 2, 1]),
  bad "vec.div.zero" (bin tV4I8 tV4I8 (.div .divTrunc)) [vI8 [7, 7, 7, 7], vI8 [1, 0, 1, 1]] .illegal,
  good "vec.max.signed" (bin tV4I8 tV4I8 (.minMax true)) [vI8 [-1, 5, 0, 3], vI8 [1, -5, 0, 4]]
    (vI8 [1, 5, 0, 4]),
  good "vec.bit.xor" (bin tV4U8 tV4U8 (.bit .xor)) [vU8 [1, 2, 3, 255], vU8 [3, 2, 1, 15]]
    (vU8 [2, 0, 2, 240]),
  good "vec.not" (un tV4U8 tV4U8 .not) [vU8 [0, 255, 15, 1]] (vU8 [255, 0, 240, 254]),
  good "vec.not.bool" (un tV4B tV4B .not) [vB [true, false, true, false]] (vB [false, true, false, true]),
  good "vec.cmp.lt" (bin tV4U8 tV4B (.cmp .lt)) [vU8 [1, 5, 3, 200], vU8 [2, 5, 1, 100]]
    (vB [true, false, false, false]),
  good "vec.cmp.lt.signed" (bin tV4I8 tV4B (.cmp .lt)) [vI8 [-1, 5, 0, 0], vI8 [1, -5, 0, 1]]
    (vB [true, false, false, true]),
  good "vec.cmp.eq.bool" (bin tV4B tV4B (.cmp .eq)) [vB [true, false, true, false],
    vB [true, true, false, false]] (vB [true, false, false, true]),
  good "vec.bool.or" (bin tV4B tV4B .boolOr) [vB [true, false, true, false],
    vB [true, true, false, false]] (vB [true, true, true, false]),
  good "vec.bool.and" (bin tV4B tV4B .boolAnd) [vB [true, false, true, false],
    vB [true, true, false, false]] (vB [true, false, false, false]),
  good "vec.intCast" (un tV4U8 tV4U32 (.intCast true)) [vU8 [1, 2, 3, 255]] (vU32 [1, 2, 3, 255]),
  bad "vec.intCast.overflow" (un tV4U32 tV4U8 (.intCast true)) [vU32 [1, 300, 3, 4]] .overflow,
  good "vec.trunc" (un tV4U32 tV4U8 .trunc) [vU32 [1, 256, 257, 511]] (vU8 [1, 0, 1, 255]),
  -- Every operand is a vector of the result's length.
  stuckOn "vec.lanes.length" (fn #[tV4U8, tV4U8] #[⟨2, tV2U8, .arith .add .wrap (.inst 0) (.inst 1)⟩,
    ret 3 (.inst 2)]) [vU8 [1, 2, 3, 4], vU8 [1, 2, 3, 4]],
  stuckOn "vec.lanes.scalar" (bin tU8 tV4U8 (.arith .add .wrap)) [u8 1, u8 2],
  -- `@splat`: a vector, or an array and its sentinel (one the export does not give has none).
  good "vec.splat" (un tU8 tV4U8 .splat) [u8 7] (vU8 [7, 7, 7, 7]),
  good "vec.splat.array" (un tU8 tArr .splat) [u8 7] (vU8 [7, 7, 7, 7]),
  stuckOn "vec.splat.sentinel" (un tU8 tArrZ .splat) [u8 7],
  good "vec.select" (fn #[tV4B, tV4U8, tV4U8] #[⟨3, tV4U8, .select (.inst 0) (.inst 1) (.inst 2)⟩,
    ret 4 (.inst 3)]) [vB [true, false, true, false], vU8 [1, 2, 3, 4], vU8 [5, 6, 7, 8]]
    (vU8 [1, 6, 3, 8]),
  -- `@reduce`: `.Add` and `.Mul` wrap, `.Min` and `.Max` by the lanes' signedness.
  good "vec.reduce.add" (un tV4U8 tU8 (.reduce .add)) [vU8 [200, 100, 1, 2]] (u8 47),
  good "vec.reduce.mul" (un tV4U8 tU8 (.reduce .mul)) [vU8 [2, 3, 4, 11]] (u8 8),
  good "vec.reduce.max.unsigned" (un tV4U8 tU8 (.reduce .max)) [vU8 [200, 5, 255, 9]] (u8 255),
  good "vec.reduce.min.unsigned" (un tV4U8 tU8 (.reduce .min)) [vU8 [200, 5, 255, 9]] (u8 5),
  good "vec.reduce.max.signed" (un tV4I8 tI8 (.reduce .max)) [vI8 [-1, 5, -128, 3]] (i8 5),
  good "vec.reduce.min.signed" (un tV4I8 tI8 (.reduce .min)) [vI8 [-1, 5, -128, 3]] (i8 (-128)),
  good "vec.reduce.and" (un tV4U8 tU8 (.reduce .and)) [vU8 [255, 15, 7, 3]] (u8 3),
  good "vec.reduce.or" (un tV4U8 tU8 (.reduce .or)) [vU8 [1, 2, 4, 8]] (u8 15),
  good "vec.reduce.xor" (un tV4U8 tU8 (.reduce .xor)) [vU8 [1, 3, 7, 15]] (u8 10),
  good "vec.reduce.bool.or" (un tV4B tBool (.reduce .or)) [vB [false, false, true, false]] (.bool true),
  good "vec.reduce.bool.and" (un tV4B tBool (.reduce .and)) [vB [true, true, false, true]] (.bool false),
  good "vec.reduce.bool.xor" (un tV4B tBool (.reduce .xor)) [vB [true, true, false, false]] (.bool false),
  stuckOn "vec.reduce.bool.min" (un tV4B tBool (.reduce .min)) [vB [true, true, true, false]],
  -- `@shuffle`: lane `k` of `a`, of `b`, or a comptime value.
  good "vec.shuffle" (shuffle2 #[.a 3, .b 0, .a 1, .value (cU8 9)]) [vU8 [1, 2, 3, 4], vU8 [5, 6, 7, 8]]
    (vU8 [4, 5, 2, 9]),
  good "vec.shuffle.one" (un tV4U8 tV4U8 fun a => .shuffle a none #[.a 3, .a 2, .a 1, .a 0])
    [vU8 [1, 2, 3, 4]] (vU8 [4, 3, 2, 1]),
  good "vec.shuffle.narrow" (un tV4U8 tV2U8 fun a => .shuffle a none #[.a 3, .a 0]) [vU8 [1, 2, 3, 4]]
    (vU8 [4, 1]),
  stuckOn "vec.shuffle.undef" (shuffle2 #[.a 0, .undef, .a 1, .a 2]) [vU8 [1, 2, 3, 4], vU8 [5, 6, 7, 8]],
  stuckOn "vec.shuffle.mask" (shuffle2 #[.a 0, .a 1, .a 2]) [vU8 [1, 2, 3, 4], vU8 [5, 6, 7, 8]],
  -- An array as the vector of its items (without the sentinel), and back.
  good "vec.fromArray" (un tArr tV4U8 .arrayToVector) [vU8 [1, 2, 3, 4]] (vU8 [1, 2, 3, 4]),
  good "vec.fromArray.sentinel" (un tArrZ tV2U8 .arrayToVector) [vU8 [3, 4, 0]] (vU8 [3, 4]),
  good "vec.bitcast.fromArray" (un tArr tV4U8 (.bitcast false)) [vU8 [1, 2, 3, 4]] (vU8 [1, 2, 3, 4]),
  good "vec.bitcast.toArray" (un tV4U8 tArr (.bitcast false)) [vU8 [1, 2, 3, 4]] (vU8 [1, 2, 3, 4]),
  stuckOn "vec.bitcast.length" (un tArr tV2U8 (.bitcast false)) [vU8 [1, 2, 3, 4]],
  -- Up to Zig 0.16 a `@bitCast` of a vector to an integer reinterprets its memory.
  good "vec.bitcast.int.memory" { un tV4U8 tU32 (.bitcast false) with dialect := .ofVersion .v0_16_0 }
    [vU8 [1, 2, 3, 4]] (u32 0x04030201),
  good "vec.item" (un tV4U8 tU8 (.arrayElemVal · (cIdx 2))) [vU8 [1, 2, 3, 4]] (u8 3),
  bad "vec.item.bounds" (un tV4U8 tU8 (.arrayElemVal · (cIdx 4))) [vU8 [1, 2, 3, 4]] .illegal,
  -- In memory: the lanes one after the other (`u8`), bit-packed (`u7` with the LLVM backend,
  -- `bool`), or at their stride and padded to the alignment (the self-hosted x86_64 backend).
  good "vec.mem" (roundTrip tV4U8 tPV4U8) [vU8 [1, 2, 3, 4]] (vU8 [1, 2, 3, 4]),
  good "vec.mem.bytes" (aggLocal tV4U8 tPV4U8 #[store 3 2 (.inst 0), ⟨4, tPU32, .bitcast false (.inst 2)⟩,
    load 5 tU32 4, ret 6 (.inst 5)]) [vU8 [1, 2, 3, 4]] (u32 67305985),
  good "vec.mem.bool" (roundTrip tV4B tPV4B) [vB [true, false, true, true]] (vB [true, false, true, true]),
  good "vec.mem.packed" (roundTrip tV4U7 tPV4U7) [.ofList [u7 1, u7 2, u7 3, u7 127]]
    (.ofList [u7 1, u7 2, u7 3, u7 127]),
  good "vec.mem.strided" (roundTrip tV3U8s tPV3U8s) [vU8 [1, 2, 3]] (vU8 [1, 2, 3]),
  stuckOn "vec.mem.nolayout" (roundTrip tV4U7x tPV4U7x) [.ofList [u7 1, u7 2, u7 3, u7 4]],
  -- An item through the vector's pointer: lanes with a byte of their own only, after the
  -- bounds check.
  ⟨"vec.item.ptr", withBytes fun p => exec (fn #[tPV4U8] #[⟨1, tU8, .ptrElemVal (.inst 0) (cIdx 2)⟩,
    ret 2 (.inst 1)]) [.ptr p], .val (u8 30)⟩,
  good "vec.item.ptr.strided" (aggLocal tV3U8s tPV3U8s #[store 3 2 (.inst 0),
    ⟨4, tU8, .ptrElemVal (.inst 2) (cIdx 2)⟩, ret 5 (.inst 4)]) [vU8 [1, 2, 3]] (u8 3),
  -- An `f32` fills its lane: the bytes 10, 20, 30, 40.
  ⟨"vec.item.ptr.float", withBytes fun p =>
    let f := fn #[types.size] #[⟨1, tF32, .ptrElemVal (.inst 0) (cIdx 0)⟩, ret 2 (.inst 1)]
    exec { f with types := types.push (.ptr "one" false tV3F32), layouts := layouts.push (ptrLayout 4) } [.ptr p],
    .val (s32 0x281E140A)⟩,
  -- At the LLVM dialect, whose `u7` in memory has a dictionary: the byte 20 would read as `u7 20`.
  ⟨"vec.item.ptr.bits", withBytes fun p => exec { fn #[tPV4U7] #[⟨1, tU7, .ptrElemVal (.inst 0) (cIdx 1)⟩,
    ret 2 (.inst 1)] with dialect := llvm .v0_17_1 } [.ptr p], .stuck⟩,
  ⟨"vec.item.ptr.bool", withBytes fun p => exec (fn #[tPV4B] #[⟨1, tBool, .ptrElemVal (.inst 0) (cIdx 1)⟩,
    ret 2 (.inst 1)]) [.ptr p], .stuck⟩,
  ⟨"vec.item.ptr.bits.bounds", withBytes fun p => exec (fn #[tPV4U7] #[⟨1, tU7,
    .ptrElemVal (.inst 0) (cIdx 4)⟩, ret 2 (.inst 1)]) [.ptr p], .err .illegal⟩]

/-! ## Shifts, bit counts, bit permutations, integer `@abs` and the overflow builtins -/

/-- `f(a, b) = op a b` at the result type `rt`, for operands of two types. -/
def bin2 (s t rt : TyId) (op : Val → Val → Op) : Func :=
  fn #[s, t] #[⟨2, rt, op (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]

def u1 (n : Nat) : Value := .int false 1 (BitVec.ofNat 1 n)
def u3 (n : Nat) : Value := .int false 3 (BitVec.ofNat 3 n)
def u4 (n : Nat) : Value := .int false 4 (BitVec.ofNat 4 n)
def u16 (n : Nat) : Value := .int false 16 (BitVec.ofNat 16 n)

/-- A shift of a `t` by a `u3`, the count type of `u8` and of `u7`. -/
def shift (op : ShiftOp) (t : TyId := tU8) : Func := bin2 t tU3 t (.shift op)

def intBitChecks : List Check := [
  good "shift.shl" (shift .shl) [u8 3, u3 2] (u8 12),
  good "shift.shl.truncates" (shift .shl) [u8 200, u3 1] (u8 144),
  -- The count of a width that is no power of two can reach the width: illegal, not zero.
  good "shift.shl.last" (shift .shl tU7) [u7 1, u3 6] (u7 64),
  bad "shift.shl.count" (shift .shl tU7) [u7 1, u3 7] .illegal,
  good "shift.shr" (shift .shr) [u8 200, u3 3] (u8 25),
  good "shift.shr.signed" (shift .shr tI8) [i8 (-101), u3 2] (i8 (-26)),
  bad "shift.shr.count" (shift .shr tU7) [u7 64, u3 7] .illegal,
  good "shift.shlSat" (shift .shlSat) [u8 3, u3 2] (u8 12),
  good "shift.shlSat.clamp" (shift .shlSat) [u8 200, u3 1] (u8 255),
  good "shift.shlSat.signed" (shift .shlSat tI8) [i8 (-100), u3 1] (i8 (-128)),
  -- `<<|` takes any count: past the width a nonzero operand saturates.
  good "shift.shlSat.count" (bin tU8 tU8 (.shift .shlSat)) [u8 1, u8 200] (u8 255),
  good "shift.shlSat.count.zero" (bin tU8 tU8 (.shift .shlSat)) [u8 0, u8 200] (u8 0),
  good "shift.shlExact" (shift .shlExact) [u8 3, u3 2] (u8 12),
  bad "shift.shlExact.lost" (shift .shlExact) [u8 200, u3 1] .illegal,
  bad "shift.shlExact.sign" (shift .shlExact tI8) [i8 100, u3 1] .illegal,
  good "shift.shlExact.signed" (shift .shlExact tI8) [i8 (-3), u3 2] (i8 (-12)),
  good "shift.shrExact" (shift .shrExact) [u8 12, u3 2] (u8 3),
  bad "shift.shrExact.lost" (shift .shrExact) [u8 13, u3 2] .illegal,
  good "shift.shrExact.signed" (shift .shrExact tI8) [i8 (-12), u3 2] (i8 (-3)),
  -- A count is a natural number: a signed constant that is negative has no meaning.
  good "shift.count.signed" (un tU8 tU8 (.shift .shl · (.int tI8 2))) [u8 3] (u8 12),
  stuckOn "shift.count.negative" (un tU8 tU8 (.shift .shlSat · (.int tI8 (-1)))) [u8 1],
  stuckOn "shift.width" (bin2 tU32 tU3 tU8 (.shift .shl)) [u32 1, u3 1],
  -- The result of a bit count is as wide as its instruction's type, here `u4`.
  good "count.clz" (un tU8 tU4 (.countBits .clz)) [u8 1] (u4 7),
  good "count.clz.zero" (un tU8 tU4 (.countBits .clz)) [u8 0] (u4 8),
  good "count.clz.odd" (un tU7 tU3 (.countBits .clz)) [u7 1] (u3 6),
  good "count.ctz" (un tU8 tU4 (.countBits .ctz)) [u8 8] (u4 3),
  good "count.ctz.zero" (un tU8 tU4 (.countBits .ctz)) [u8 0] (u4 8),
  good "count.pop" (un tU8 tU4 (.countBits .popcount)) [u8 7] (u4 3),
  good "count.pop.signed" (un tI8 tU4 (.countBits .popcount)) [i8 (-1)] (u4 8),
  good "permute.byteSwap" (un tU32 tU32 (.permuteBits .byteSwap)) [u32 0x01020304] (u32 0x04030201),
  good "permute.byteSwap.16" (un tU16 tU16 (.permuteBits .byteSwap)) [u16 0x0102] (u16 0x0201),
  stuckOn "permute.byteSwap.bits" (un tU7 tU7 (.permuteBits .byteSwap)) [u7 1],
  good "permute.bitReverse" (un tU8 tU8 (.permuteBits .bitReverse)) [u8 6] (u8 96),
  good "permute.bitReverse.signed" (un tI8 tI8 (.permuteBits .bitReverse)) [i8 1] (i8 (-128)),
  -- `@abs` is unsigned, so that of `minInt` fits; an unsigned operand is its own.
  good "abs.int" (un tI8 tU8 .abs) [i8 (-5)] (u8 5),
  good "abs.int.positive" (un tI8 tU8 .abs) [i8 5] (u8 5),
  good "abs.int.min" (un tI8 tU8 .abs) [i8 (-128)] (u8 128),
  good "abs.int.unsigned" (un tU8 tU8 .abs) [u8 200] (u8 200),
  good "overflow.add" (bin tU8 tOvU8 (.withOverflow .add)) [u8 3, u8 4] (.ofList [u8 7, u1 0]),
  good "overflow.add.wraps" (bin tU8 tOvU8 (.withOverflow .add)) [u8 200, u8 100] (.ofList [u8 44, u1 1]),
  good "overflow.sub" (bin tU8 tOvU8 (.withOverflow .sub)) [u8 5, u8 3] (.ofList [u8 2, u1 0]),
  good "overflow.sub.wraps" (bin tU8 tOvU8 (.withOverflow .sub)) [u8 3, u8 5] (.ofList [u8 254, u1 1]),
  good "overflow.mul" (bin tU8 tOvU8 (.withOverflow .mul)) [u8 3, u8 5] (.ofList [u8 15, u1 0]),
  good "overflow.mul.wraps" (bin tU8 tOvU8 (.withOverflow .mul)) [u8 20, u8 20] (.ofList [u8 144, u1 1]),
  -- The signedness of the flag is the result type's.
  good "overflow.add.signed" (bin tI8 tOvI8 (.withOverflow .add)) [i8 100, i8 100] (.ofList [i8 (-56), u1 1]),
  good "overflow.add.signed.fits" (bin tI8 tOvI8 (.withOverflow .add)) [i8 (-1), i8 1] (.ofList [i8 0, u1 0]),
  good "overflow.sub.signed" (bin tI8 tOvI8 (.withOverflow .sub)) [i8 (-100), i8 100] (.ofList [i8 56, u1 1]),
  good "overflow.flag" (fn #[tU8, tU8] #[⟨2, tOvU8, .withOverflow .add (.inst 0) (.inst 1)⟩,
    ⟨3, tU1, .structFieldVal (.inst 2) 1⟩, ret 4 (.inst 3)]) [u8 200, u8 100] (u1 1),
  good "overflow.shl" (bin2 tU8 tU3 tOvU8 .shlWithOverflow) [u8 3, u3 2] (.ofList [u8 12, u1 0]),
  good "overflow.shl.lost" (bin2 tU8 tU3 tOvU8 .shlWithOverflow) [u8 200, u3 1] (.ofList [u8 144, u1 1]),
  good "overflow.shl.sign" (bin2 tI8 tU3 tOvI8 .shlWithOverflow) [i8 64, u3 1] (.ofList [i8 (-128), u1 1]),
  bad "overflow.shl.count" (bin2 tU7 tU3 tOvU7 .shlWithOverflow) [u7 1, u3 7] .illegal,
  -- A result that is no pair of the operands' type and a `u1`, or of vectors of one length.
  stuckOn "overflow.type.int" (bin tU8 tU8 (.withOverflow .add)) [u8 1, u8 2],
  stuckOn "overflow.type.flag" (bin tU8 tTup (.withOverflow .add)) [u8 1, u8 2],
  stuckOn "overflow.type.flag.width" (bin tU8 tPairU8 (.withOverflow .add)) [u8 1, u8 2],
  stuckOn "overflow.type.mixed" (bin tV4U8 tOvMixed (.withOverflow .add)) [vU8 [1, 2, 3, 4], vU8 [1, 2, 3, 4]],
  stuckOn "overflow.type.length" (bin tV2U8 tOvLen (.withOverflow .add)) [vU8 [1, 2], vU8 [1, 2]],
  -- On vectors, lane by lane; the overflow builtins give a vector of results and one of flags.
  good "vec.shift.shl" (bin2 tV4U8 tV4U3 tV4U8 (.shift .shl)) [vU8 [1, 3, 200, 255], .ofList [u3 0, u3 2, u3 1, u3 7]]
    (vU8 [1, 12, 144, 128]),
  bad "vec.shift.count" (bin2 tV4U7 tV4U3 tV4U7 (.shift .shr))
    [.ofList [u7 1, u7 2, u7 3, u7 4], .ofList [u3 0, u3 1, u3 7, u3 0]] .illegal,
  good "vec.count.clz" (un tV4U8 tV4U4 (.countBits .clz)) [vU8 [0, 1, 128, 16]] (.ofList [u4 8, u4 7, u4 0, u4 3]),
  good "vec.permute.bitReverse" (un tV4U8 tV4U8 (.permuteBits .bitReverse)) [vU8 [1, 2, 6, 255]]
    (vU8 [128, 64, 96, 255]),
  good "vec.abs" (un tV4I8 tV4U8 .abs) [vI8 [-1, 5, -128, 0]] (vU8 [1, 5, 128, 0]),
  good "vec.overflow.add" (bin tV4U8 tOvV4U8 (.withOverflow .add)) [vU8 [200, 1, 255, 0], vU8 [100, 1, 1, 0]]
    (.ofList [vU8 [44, 2, 0, 0], .ofList [u1 1, u1 0, u1 1, u1 0]]),
  good "vec.overflow.mul.signed" (bin tV4I8 tOvV4I8 (.withOverflow .mul)) [vI8 [-128, 2, 16, -1], vI8 [-1, 3, 8, 1]]
    (.ofList [vI8 [-128, 6, -128, -1], .ofList [u1 1, u1 0, u1 1, u1 0]]),
  good "vec.overflow.shl" (bin2 tV4U8 tV4U3 tOvV4U8 .shlWithOverflow)
    [vU8 [1, 200, 3, 255], .ofList [u3 7, u3 1, u3 2, u3 0]]
    (.ofList [vU8 [128, 144, 12, 255], .ofList [u1 0, u1 1, u1 0, u1 0]]),
  -- A register local beside such an operation stays one.
  inRegs "beside.shift" (localFn #[⟨4, tU8, .shift .shl (.inst 3) (.inst 0)⟩,
    ⟨5, tOvU8, .withOverflow .add (.inst 3) (.inst 0)⟩, ⟨6, tOvU8, .shlWithOverflow (.inst 3) (.inst 0)⟩,
    ⟨7, tU4, .countBits .clz (.inst 3)⟩, ⟨8, tU8, .permuteBits .bitReverse (.inst 3)⟩]) true]
  -- So it does beside every operation on other values; as an operand it takes only the uses through it.
  ++ (usesOf (.inst 3)).map (fun (n, op) => inRegs s!"by.{n}" (localFn #[⟨4, tU8, op⟩]) true)
  ++ (usesOf (.inst 1)).map fun (n, op) =>
    inRegs s!"use.{n}" (localFn #[⟨4, tU8, op⟩]) (["store.through", "store.const", "retLoad", "asm.out"].contains n)

/-! ## The bits of every packable type

Packed structs, packed unions, arrays and vectors of floats, `void`, unions, vectors and enums
(`Sem.packedOf`), and Zig 0.17's `@bitCast` through the logical bits. The ids follow the unions':
`Fl = packed struct { a: u8, x: f16, b: u8 }` (`x` at bit 8), `Us = packed struct { u: Nib, t: u4 }`,
`Vs = packed struct { v: @Vector(2, u3), b: u2 }`, `Uf = packed union { i: u32, x: f32 }`,
`Pp = packed struct { p: *u8 }` (no bits: a pointer), `E16 = enum(u16) { a = 0x0201, b = 5 }`, and the
slice `[]align(4) u8`, its optional. -/

def lb (k : Nat) : TyId := types.size + pkTypes.size + unTypes.size + k
def lbFl : TyId := lb 0
def lbPFl : TyId := lb 1
def lbBpX : TyId := lb 2
def lbUs : TyId := lb 3
def lbV2U3 : TyId := lb 4
def lbVs : TyId := lb 5
def lbArrU16 : TyId := lb 6
def lbArrF16 : TyId := lb 7
def lbUf : TyId := lb 8
def lbPp : TyId := lb 9
def lbE16 : TyId := lb 10
def lbArrFl : TyId := lb 11
def lbArrP : TyId := lb 12
def lbSl4 : TyId := lb 13
def lbOptSl4 : TyId := lb 14

def lbTypes : Array Ty := #[
  .struct "Fl" "packed" #[("a", tU8), ("x", tF16), ("b", tU8)], .ptr "one" false lbFl, .ptr "one" false tF16,
  .struct "Us" "packed" #[("u", unNib), ("t", pkU4)], .vector 2 pkU3,
  .struct "Vs" "packed" #[("v", lbV2U3), ("b", pkU2)], .array 2 unU16 false, .array 2 tF16 false,
  .union "Uf" "packed" none #[("i", tU32), ("x", tF32)], .struct "Pp" "packed" #[("p", tPU8)],
  .enum "E16" unU16 true #[("a", 0x0201), ("b", 5)], .array 2 lbFl false, .array 1 tPU8 false,
  .ptr "slice" false tU8, .optional lbSl4]

def lbLayouts : Array Layout := #[
  { size := some 4, align := some 4 }, ptrLayout 4, bitPtrLayout 4 8, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 }, { size := some 4, align := some 2 },
  { size := some 4, align := some 2 }, { size := some 4, align := some 4 }, { size := some 8, align := some 8 },
  { size := some 2, align := some 2 }, { size := some 8, align := some 4 }, { size := some 8, align := some 8 },
  { size := some 16, align := some 8, ptrAlign := some 4 }, { size := some 16, align := some 8 }]

def lfn (params : Array TyId) (body : Array Inst) : Func :=
  { fn params body with
    types := types ++ pkTypes ++ unTypes ++ lbTypes, layouts := layouts ++ pkLayouts ++ unLayouts ++ lbLayouts }

/-- `f(a) = op a` at the result type `rt`. -/
def lun (pt rt : TyId) (op : Val → Op := .bitcast false) : Func :=
  lfn #[pt] #[⟨1, rt, op (.inst 0)⟩, ret 2 (.inst 1)]

/-- A `f16` of the bits `n`: 1.0 is 0x3C00, a NaN 0x7E00. -/
def f16v (n : Nat) : Value := fv .f16 n

def u16v (n : Nat) : Value := .int false 16 (BitVec.ofNat 16 n)

/-- A `Fl { a, x, b }`. -/
def fl (a x b : Nat) : Value := .ofList [u8 a, f16v x, u8 b]

/-- `p.* = v` for the argument `v : Fl` in a stack local, then `rest` with the local's pointer at 2. -/
def onFl (rest : Array Inst) : Func :=
  lfn #[lbFl] (#[⟨1, lbPFl, .alloc⟩, ⟨2, lbPFl, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0)] ++ rest)

/-- `op` on two values of the type `t`. -/
def lcmp (t : TyId) (op : CmpOp) : Func :=
  lfn #[t, t] #[⟨2, tBool, .cmp op (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]

def bitsChecks : List Check := [
  -- A float field: its IEEE bits, `x` at bit 8 (0x3C00 is 1.0).
  good "bits.float.to.int" (lun lbFl tU32) [fl 7 0x3C00 9] (u32 0x093C0007),
  good "bits.float.from.int" (lun tU32 lbFl) [u32 0x093C0007] (fl 7 0x3C00 9),
  good "bits.float.const" (lfn #[] #[ret 0 (.int lbFl 0x093C0007)]) [] (fl 7 0x3C00 9),
  good "bits.float.field" (lun lbFl tF16 (.structFieldVal · 1)) [fl 7 0x3C00 9] (f16v 0x3C00),
  -- A NaN's bits are not determined: no `@bitCast` and no `==` of them.
  bad "bits.float.nan" (lun lbFl tU32) [fl 7 0x7E00 9] .unspecified,
  bad "bits.float.eq.nan" (lcmp lbFl .eq) [fl 7 0x7E00 9, fl 7 0x7E00 9] .unspecified,
  good "bits.float.eq" (lcmp lbFl .eq) [fl 7 0x3C00 9, fl 7 0x3C00 9] (.bool true),
  -- The comparison is of the bits: +0 and -0 differ.
  good "bits.float.eq.zero" (lcmp lbFl .ne) [fl 7 0 9, fl 7 0x8000 9] (.bool true),
  stuckOn "bits.float.arg" (lfn #[lbFl] #[ret 1 (.inst 0)]) [.ofList [u8 7, u16v 0x3C00, u8 9]],
  -- In memory: a NaN's bits are undefined bytes, the other fields' are kept.
  good "bits.float.mem" (onFl #[load 4 lbFl 2, ret 5 (.inst 4)]) [fl 7 0x3C00 9] (fl 7 0x3C00 9),
  bad "bits.float.mem.nan" (onFl #[load 4 lbFl 2, ret 5 (.inst 4)]) [fl 7 0x7E00 9] .unspecified,
  good "bits.float.mem.nan.beside" (onFl #[⟨4, tMany, .bitcast false (.inst 2)⟩,
    ⟨5, tMany, .ptrAdd false (.inst 4) (cIdx 3)⟩, load 6 tU8 5, ret 7 (.inst 6)]) [fl 7 0x7E00 9] (u8 9),
  -- Through a bit-pointer to the float.
  good "bits.float.ptr.load" (onFl #[⟨4, lbBpX, .fieldPtr (.inst 2) 1⟩, load 5 tF16 4, ret 6 (.inst 5)])
    [fl 7 0x3C00 9] (f16v 0x3C00),
  good "bits.float.ptr.store" (onFl #[⟨4, lbBpX, .fieldPtr (.inst 2) 1⟩, store 5 4 (.float tF16 0x4000),
    load 6 lbFl 2, ret 7 (.inst 6)]) [fl 7 0x3C00 9] (fl 7 0x4000 9),
  bad "bits.float.ptr.store.nan" (onFl #[⟨4, lbBpX, .fieldPtr (.inst 2) 1⟩, store 5 4 (.float tF16 0x7E00),
    load 6 tF16 4, ret 7 (.inst 6)]) [fl 7 0x3C00 9] .unspecified,
  -- The atomic messages are integer bytes: none for a value whose bits can be undetermined.
  ⟨"bits.float.atomic", pure (.bool (atomicFor? (pfn #[] #[]) .load pkF).isNone), .val (.bool true)⟩,
  -- A packed union in a packed struct: its bits, an undefined one not determined.
  good "bits.union.from.int" (lun tU8 lbUs) [u8 0x35] (.ofList [.bytes #[.part 4 5], pkInt 4 3]),
  good "bits.union.to.int" (lun lbUs tU8) [.ofList [.bytes #[.part 4 5], pkInt 4 3]] (u8 0x35),
  bad "bits.union.undef" (lun lbUs tU8) [.ofList [.bytes #[.part 3 5], pkInt 4 3]] .unspecified,
  -- A packed union with a float field.
  good "bits.union.float" (lfn #[tU32] #[⟨1, lbUf, .unionInit 0 (.inst 0)⟩,
    ⟨2, tF32, .structFieldVal (.inst 1) 1⟩, ret 3 (.inst 2)]) [u32 0x3F800000] (fv .f32 0x3F800000),
  bad "bits.union.float.nan" (lfn #[tF32] #[⟨1, lbUf, .unionInit 1 (.inst 0)⟩,
    ⟨2, tU32, .structFieldVal (.inst 1) 0⟩, ret 3 (.inst 2)]) [fv .f32 0x7FC00000] .unspecified,
  -- A vector in a packed struct: lane 0 lowest.
  good "bits.vector.from.int" (lun tU8 lbVs) [u8 0b10_110_001]
    (.ofList [.ofList [pkInt 3 1, pkInt 3 6], pkInt 2 2]),
  good "bits.vector.to.int" (lun lbVs tU8) [.ofList [.ofList [pkInt 3 1, pkInt 3 6], pkInt 2 2]]
    (u8 0b10_110_001),
  -- A pointer has no bits.
  stuckOn "bits.pointer" (lun tU64 lbPp) [u64 8],
  -- Zig 0.17's `@bitCast` of arrays and vectors: item 0 in the lowest bits, no padding.
  good "bits.cast.array.to.int" (lun tArr tU32) [vU8 [1, 2, 3, 4]] (u32 0x04030201),
  good "bits.cast.int.to.array" (lun tU32 tArr) [u32 0x04030201] (vU8 [1, 2, 3, 4]),
  good "bits.cast.array.to.array" (lun lbArrU16 tArr) [.ofList [u16v 0x0201, u16v 0x0403]] (vU8 [1, 2, 3, 4]),
  good "bits.cast.vector.to.int" (lun tV4U8 tU32) [vU8 [1, 2, 3, 4]] (u32 0x04030201),
  good "bits.cast.vector.unaligned" (lun tV4U3 tU12) [.ofList [pkInt 3 1, pkInt 3 2, pkInt 3 3, pkInt 3 4]]
    (.int false 12 2257),
  good "bits.cast.vector.bool" (lun tV4B pkU4) [.ofList [.bool true, .bool false, .bool true, .bool true]]
    (pkInt 4 13),
  good "bits.cast.array.nested" (lun lbArrFl tU64) [.ofList [fl 7 0x3C00 9, fl 1 0x4000 2]]
    (u64 0x02400001093C0007),
  good "bits.cast.big" { lun tArr tU32 with dialect := bigEndian } [vU8 [1, 2, 3, 4]] (u32 0x04030201),
  bad "bits.cast.float.nan" (lun lbArrF16 tU32) [.ofList [f16v 0x3C00, f16v 0x7E00]] .unspecified,
  good "bits.cast.float" (lun lbArrF16 tU32) [.ofList [f16v 0x3C00, f16v 0x4000]] (u32 0x40003C00),
  good "bits.cast.void" (lun tArrU0 tVoid) [.ofList [.int false 0 0, .int false 0 0]] .void,
  stuckOn "bits.cast.width" (lun tArr tU64) [vU8 [1, 2, 3, 4]],
  -- Bits that are no value of an item, and an enum on a side: its tag, checked with safety.
  good "bits.cast.enum.items" (lun unU16 tArrL) [u16v 0x0201] (.ofList [u8 1, u8 2]),
  bad "bits.cast.enum.items.unnamed" (lun unU16 tArrL) [u16v 0x0901] .illegal,
  good "bits.cast.to.enum" (lun tArr2 lbE16) [vU8 [1, 2]] (u16v 0x0201),
  bad "bits.cast.to.enum.unnamed" (lun tArr2 lbE16) [vU8 [9, 2]] .illegal,
  bad "bits.cast.to.enum.unnamed.safe" (lun tArr2 lbE16 (.bitcast true)) [vU8 [9, 2]] .panic,
  stuckOn "bits.cast.to.enum.width" (lun tArr lbE16) [vU8 [1, 2, 0, 0]],
  good "bits.cast.of.enum" (lun lbE16 tArr2) [u16v 0x0201] (vU8 [1, 2]),
  -- A sentinel's bits have no single meaning, a pointer's none.
  stuckOn "bits.cast.sentinel" (lun unU16 tArrZ) [u16v 0x0201],
  stuckOn "bits.cast.pointer" (lun lbArrP tU64) [.ofList [.ptr ⟨none, 8⟩]],
  -- Up to Zig 0.16 the cast reinterprets memory.
  good "bits.cast.memory" { lun tArr tU32 with dialect := .ofVersion .v0_16_0 } [vU8 [1, 2, 3, 4]] (u32 0x04030201)]

/-- `f(a) = op a` for a pointer into `withBytes`'s bytes made by `arg`, compared with `want p`. -/
def castIs (name : String) (f : Func) (arg want : Zig.Ptr → Value) : Check :=
  ⟨name, withBytes fun p => do pure (.bool (decide ((← exec f [arg p]) = want p))), .val (.bool true)⟩

def castBad (name : String) (f : Func) (arg : Zig.Ptr → Value) : Check :=
  ⟨name, withBytes fun p => exec f [arg p], .err .illegal⟩

/-- Casts between `bool` and `u1`, and of optional pointers and slices. -/
def ptrCastChecks : List Check :=
  let cast (s t : TyId) := un s t (.bitcast false)
  let off (k : Nat) (p : Zig.Ptr) : Zig.Ptr := p.elem 1 (BitVec.ofNat 64 k)
  [ good "cast.bool.to.int" (cast tBool tU1) [.bool true] (u1 1),
    good "cast.bool.to.int.false" (cast tBool tU1) [.bool false] (u1 0),
    good "cast.int.to.bool" (cast tU1 tBool) [u1 1] (.bool true),
    good "cast.int.to.bool.false" (cast tU1 tBool) [u1 0] (.bool false),
    stuckOn "cast.bool.width" (cast tBool tU8) [.bool true],
    -- `?*u8` to `*u8` (unwrap): null is illegal behaviour; to `*u32` the address is checked first.
    castIs "cast.opt.unwrap" (cast tOptP tPU8) (.optSome <| .ptr ·) .ptr,
    bad "cast.opt.unwrap.null" (cast tOptP tPU8) [.optNone] .illegal,
    castIs "cast.opt.unwrap.aligned" (cast tOptP tPU32) (.optSome <| .ptr ·) .ptr,
    castBad "cast.opt.unwrap.misaligned" (cast tOptP tPU32) fun p => .optSome (.ptr (off 1 p)),
    -- `?*u8` to `usize`: null is 0.
    good "cast.opt.addr.null" (cast tOptP tU64) [.optNone] (u64 0),
    good "cast.opt.addr" (cast tOptP tU64) [.optSome (.ptr ⟨none, 77⟩)] (u64 77),
    good "cast.opt.addr.w32" (fn32 #[tOptP] #[⟨1, tU32, .bitcast false (.inst 0)⟩, ret 2 (.inst 1)])
      [.optSome (.ptr ⟨none, 77⟩)] (u32 77),
    good "cast.opt.addr.w32.null" (fn32 #[tOptP] #[⟨1, tU32, .bitcast false (.inst 0)⟩, ret 2 (.inst 1)])
      [.optNone] (u32 0),
    bad "cast.opt.addr.w32.wide" (fn32 #[tOptP] #[⟨1, tU32, .bitcast false (.inst 0)⟩, ret 2 (.inst 1)])
      [.optSome (.ptr ⟨none, 4294967301⟩)] .unspecified,
    -- `usize` to `?*T`: 0 is null, any other address is checked.
    good "cast.addr.opt.null" (cast tU64 tOptP32) [u64 0] .optNone,
    good "cast.addr.opt" (cast tU64 tOptP32) [u64 8] (.optSome (.ptr ⟨none, 8⟩)),
    bad "cast.addr.opt.misaligned" (cast tU64 tOptP32) [u64 4097] .illegal,
    stuckOn "cast.addr.opt.width" (cast tU32 tOptP32) [u32 8],
    -- `*u8` and `?*u8` to `?*u32`, a stricter alignment: checked, not for null.
    castIs "cast.opt.align" (cast tPU8 tOptP32) .ptr (.optSome <| .ptr ·),
    castBad "cast.opt.align.misaligned" (cast tPU8 tOptP32) fun p => .ptr (off 2 p),
    castIs "cast.opt.align.of.opt" (cast tOptP tOptP32) (.optSome <| .ptr ·) (.optSome <| .ptr ·),
    castBad "cast.opt.align.of.opt.misaligned" (cast tOptP tOptP32) fun p => .optSome (.ptr (off 2 p)),
    good "cast.opt.align.null" (cast tOptP tOptP32) [.optNone] .optNone,
    -- Slices to a stricter alignment.
    castIs "cast.slice.align" (lun tSlice lbSl4) whole whole,
    castBad "cast.slice.align.misaligned" (lun tSlice lbSl4) fun p => .slice ⟨off 1 p, 3⟩,
    castIs "cast.slice.align.opt" (lun tSlice lbOptSl4) whole (.optSome <| whole ·),
    castBad "cast.slice.align.opt.misaligned" (lun tSlice lbOptSl4) fun p => .slice ⟨off 1 p, 3⟩,
    castIs "cast.slice.align.of.opt" (lun tOptSl lbOptSl4) (.optSome <| whole ·) (.optSome <| whole ·),
    castBad "cast.slice.align.of.opt.misaligned" (lun tOptSl lbOptSl4) fun p => .optSome (.slice ⟨off 1 p, 3⟩),
    good "cast.slice.align.null" (lun tOptSl lbOptSl4) [.optNone] .optNone,
    stuckOn "cast.slice.align.unwrap" (lun tOptSl lbSl4) [.optNone]]

/-! ## Globals -/

/-- A named global `n` (a `var` unless `isConst`). -/
def gNamed (n : String) (isConst : Bool) (ty : TyId) (init : Option Val) : Global :=
  { name := some n, ty, isConst, threadlocal := false, isExtern := false, init }

/-- An unnamed constant (a literal). -/
def gLit (ty : TyId) (init : Val) : Global :=
  { name := none, ty, isConst := true, threadlocal := false, isExtern := false, init := some init }

/-- `fn` without parameters, with the globals `gs`. -/
def fnG (gs : Array Global) (body : Array Inst) : Func :=
  { fn #[] body with globals := gs }

/-- `f` in a program of its own, run on `args` from that program's memory at program start
(`withGlobals`) for the environment `ext`; a program without one runs as it is from the empty memory. -/
def execG (f : Func) (args : List Value := []) (ext : ExtInit := {}) : Zig.MemM Value :=
  match withGlobals { funcs := #[f] } with
  | .ok s => match s.mem .fresh ext with
    | some m => do set m; execFunc s.prog oracle (s.prog.funcs.getD 0 f) args
    | none => StateT.lift Sem.stuck
  | .error _ => exec f args

def gptr (t g : Nat) (off : Nat := 0) : Val := .ptrConst t g off

def gArr (a b c d : Int) : Val := .agg tArr #[cU8 a, cU8 b, cU8 c, cU8 d]

/-- `f()` of the globals `gs` and the body `body`. -/
def globalCheck (name : String) (gs : Array Global) (body : Array Inst) (want : Outcome) : Check :=
  ⟨name, execG (fnG gs body), want⟩

/-- The byte `k` of a global of the type `t` with the initial value `v`, before the globals `gs`. -/
def initByte (name : String) (t : TyId) (v : Val) (k : Nat) (want : Outcome) (gs : Array Global := #[]) : Check :=
  ⟨name, execG { ufn #[] #[⟨0, tU8, .load (gptr tPU8 0 k)⟩, ret 1 (.inst 0)] with
    globals := #[gNamed "g" true t (some v)] ++ gs }, want⟩

/-- A byte that is not determined. -/
def undet : Outcome := .err .unspecified

/-- An `extern` global. -/
def gExt (t : TyId) (init : Option Val := none) : Global :=
  { gNamed "g" false t init with isExtern := true }

/-- An environment that gives `g` the value `v`. -/
def gives (v : Value) (storage : List Zig.ExternBlock := []) : ExtInit :=
  { value := fun n => if n == "g" then some v else none, storage }

/-- A `threadlocal` global. -/
def gTls (n : String) (t : TyId) (init : Val) : Global :=
  { gNamed n false t (some init) with threadlocal := true }

/-- The byte `k` of a variable of the type `t` after a store of the constant `v`. -/
def storeByte (name : String) (t : TyId) (v : Val) (k : Nat) (want : Outcome) : Check :=
  ⟨name, execG { ufn #[] #[⟨0, tVoid, .store (gptr tPU8 0) v⟩, ⟨1, tU8, .load (gptr tPU8 0 k)⟩, ret 2 (.inst 1)] with
    globals := #[gNamed "g" false t (some (.undef t))] }, want⟩

/-- Every kind of constant with an `undefined` part, byte by byte: the defined parts and the `undefined` ones
around them, where `mk` puts the constant in memory. -/
def undefParts (mk : String → TyId → Val → Nat → Outcome → Check) : List Check :=
  let s := .agg tS #[cU8 1, .undef tU8, .int tU32 0x01020304]
  let a := .agg tArr #[cU8 1, .undef tU8, cU8 3, cU8 4]
  let o := .agg pkO #[.undef pkU4, .agg pkI #[.int pkU4 5, cU8 7]]
  let v := .agg tV3U8s #[cU8 1, .undef tU8, cU8 3]
  let w := .agg tV4U7 #[.int tU7 1, .undef tU7, .int tU7 3, .int tU7 4]
  let d := .sliceConst tSlice (.undef tMany) (cIdx 3)
  [mk "struct" tS s 4 (.val (u8 4)), mk "struct.undef" tS s 1 undet, mk "struct.padding" tS s 2 undet,
    mk "array" tArr a 2 (.val (u8 3)), mk "array.undef" tArr a 1 undet,
    mk "array.sentinel" tArrZ (.agg tArrZ #[cU8 1, .undef tU8, cU8 0]) 2 (.val (u8 0)),
    mk "tuple.undef" tTup (.agg tTup #[.undef tU8, .bool true]) 0 undet,
    mk "opt.flag" tOpt (.optSome tOpt (.undef tU8)) 1 (.val (u8 1)),
    mk "opt.undef" tOpt (.optSome tOpt (.undef tU8)) 0 undet,
    mk "errunion.code" tEU32 (.errUnionOk tEU32 (.undef tU32)) 4 (.val (u8 0)),
    mk "errunion.undef" tEU32 (.errUnionOk tEU32 (.undef tU32)) 0 undet,
    mk "union.tag" unU (.unionVal unU 1 (.undef tU8)) 4 (.val (u8 1)),
    mk "union.undef" unU (.unionVal unU 1 (.undef tU8)) 0 undet,
    mk "packed.part" pkO o 1 (.val (u8 7)), mk "packed.undef" pkO o 0 undet,
    -- A lane at its stride is its bytes; the bits of packed lanes run on: lane 2 has the bits 14 to 20.
    mk "vec" tV3U8s v 2 (.val (u8 3)), mk "vec.undef" tV3U8s v 1 undet,
    mk "vec.bits" tV4U7 w 2 (.val (u8 0x80)), mk "vec.bits.undef" tV4U7 w 1 undet,
    -- An `undefined` pointer of a slice leaves its length determined.
    mk "slice.len" tSlice d 8 (.val (u8 3)), mk "slice.undef" tSlice d 0 undet]

/-- Every kind of initial value, byte by byte. -/
def initChecks : List Check :=
  let nan := .float tF32 0x7fc00001
  undefParts (fun n => initByte ("init." ++ n)) ++
  [ -- A `bool` is read as one: only bit 0 of its byte is determined at this dialect (`Zig.boolEncLoose`).
    globalCheck "init.tuple" #[gNamed "g" true tTup (some (.agg tTup #[.undef tU8, .bool true]))]
      #[⟨0, tBool, .load (gptr tPBool 0 1)⟩, ret 1 (.inst 0)] (.val (.bool true)),
    initByte "init.opt.payload" tOpt (.optSome tOpt (cU8 9)) 0 (.val (u8 9)),
    initByte "init.opt.null" tOpt (.optNull tOpt) 1 (.val (u8 0)),
    initByte "init.opt.null.payload" tOpt (.optNull tOpt) 0 undet,
    initByte "init.union.payload" unU (.unionVal unU 1 (cU8 9)) 0 (.val (u8 9)),
    initByte "init.union.rest" unU (.unionVal unU 1 (cU8 9)) 1 undet,
    initByte "init.union.tag.first" unTU (.unionVal unTU 1 (cU8 9)) 0 (.val (u8 7)),
    initByte "init.union.extern" unE (.unionVal unE 1 (cU8 9)) 0 (.val (u8 9)),
    initByte "init.union.extern.rest" unE (.unionVal unE 1 (cU8 9)) 1 undet,
    initByte "init.packed" pkQ (.agg pkQ #[.int pkU3 5, .bool true, .int pkU4 2]) 0 (.val (u8 45)),
    initByte "init.union.packed" unH (.unionVal unH 1 (cU8 9)) 0 (.val (u8 9)),
    initByte "init.union.packed.rest" unH (.unionVal unH 1 (cU8 9)) 1 undet,
    initByte "init.enum" tL (.enumTag tL 2) 0 (.val (u8 2)),
    -- A NaN has its exact bits as the value itself, and none under an optional.
    initByte "init.nan" tF32 nan 0 (.val (u8 1)),
    initByte "init.nan.high" tF32 nan 3 (.val (u8 0x7f)),
    initByte "init.nan.opt" tOptF32 (.optSome tOptF32 nan) 0 undet,
    initByte "init.nan.opt.flag" tOptF32 (.optSome tOptF32 nan) 4 (.val (u8 1)),
    -- A part of another type than its place has no bytes, and then the whole global has none.
    initByte "init.part.type" tS (.agg tS #[cU8 1, cU8 2, cU8 3]) 0 .stuck,
    initByte "init.agg.short" tArr (.agg tArr #[cU8 1]) 0 .stuck]

/-- A store of a constant with an `undefined` part, in memory and in a local. -/
def storePartChecks : List Check :=
  let s := .agg tS #[cU8 1, .undef tU8, .int tU32 0x01020304]
  let field (k : Nat) (pt t : TyId) := fn #[] #[⟨0, tPS, .alloc⟩, store 1 0 s, ⟨2, pt, .fieldPtr (.inst 0) k⟩,
    load 3 t 2, ret 4 (.inst 3)]
  undefParts (fun n => storeByte ("store.part." ++ n)) ++
  [ storeByte "store.part.type" tS (.agg tS #[cU8 1, .undef tU8, cU8 3]) 0 .stuck,
    storeByte "store.part.short" tArr (.agg tArr #[.undef tU8]) 0 .stuck,
    good "store.part.local" (field 2 tPU32 tU32) [] (u32 0x01020304),
    bad "store.part.local.undef" (field 1 tPU8 tU8) [] .unspecified,
    -- The whole value has an undefined byte.
    bad "store.part.local.load" (fn #[] #[⟨0, tPS, .alloc⟩, store 1 0 s, load 2 tS 0, ret 3 (.inst 2)]) [] .unspecified]

def globalChecks : List Check := initChecks ++ storePartChecks ++ [
  -- An extern union copies all fragments of a read-only global pointer.
  ⟨"global.const.union-roundtrip", execG { ufn #[]
    #[⟨0, unPUn, .unionInit 0 (gptr tPU8 0)⟩, ⟨1, tPU8, .structFieldVal (.inst 0) 0⟩,
      load 2 tU8 1, ret 3 (.inst 2)] with globals := #[gNamed "g" true tU8 (some (cU8 7))] },
    .val (u8 7)⟩,
  -- A `var` holds its initial value, takes a store, and keeps it.
  globalCheck "global.var.load" #[gNamed "g" false tU32 (some (.int tU32 7))]
    #[⟨0, tU32, .load (gptr tPU32 0)⟩, ret 1 (.inst 0)] (.val (u32 7)),
  globalCheck "global.var.store" #[gNamed "g" false tU32 (some (.int tU32 7))]
    #[⟨0, tVoid, .store (gptr tPU32 0) (.int tU32 9)⟩, ⟨1, tU32, .load (gptr tPU32 0)⟩, ret 2 (.inst 1)]
    (.val (u32 9)),
  -- A `const` is read-only: a store through `@constCast` is illegal behaviour.
  globalCheck "global.const.store" #[gNamed "g" true tU32 (some (.int tU32 7))]
    #[⟨0, tVoid, .store (gptr tPU32 0) (.int tU32 9)⟩, ret 1 (cU8 0)] (.err .illegal),
  -- An item of a `const` array through `*[4]u8`, and a pointer constant at an offset.
  globalCheck "global.const.item" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[⟨0, tPU8, .elemPtr (gptr tPArr 0) (cIdx 2)⟩, load 1 tU8 0, ret 2 (.inst 1)] (.val (u8 3)),
  globalCheck "global.offset" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[⟨0, tU8, .load (gptr tPU8 0 3)⟩, ret 1 (.inst 0)] (.val (u8 4)),
  -- A struct constant: its fields at the layout's offsets.
  globalCheck "global.struct" #[gNamed "s" true tS (some (.agg tS #[cU8 1, cU8 2, .int tU32 0x01020304]))]
    #[⟨0, tPU32, .fieldPtr (gptr tPS 0) 2⟩, ⟨1, tU32, .load (.inst 0)⟩, ret 2 (.inst 1)]
    (.val (u32 0x01020304)),
  -- `undefined` is undefined bytes.
  globalCheck "global.undefined" #[gNamed "g" false tU8 (some (.undef tU8))]
    #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)] (.err .unspecified),
  -- An error union with an error and one with a payload.
  globalCheck "global.err" #[gNamed "r" true tEU (some (.errUnionErr tEU "B"))]
    #[⟨0, tEU, .load (gptr tPEU 0)⟩, ⟨1, tSet, .errCode (.inst 0)⟩, ret 2 (.inst 1)] (.val (.errName "B")),
  globalCheck "global.err.ok" #[gNamed "r" true tEU (some (.errUnionOk tEU (cU8 7)))]
    #[⟨0, tPU8, .errPayloadPtr false (gptr tPEU 0)⟩, load 1 tU8 0, ret 2 (.inst 1)] (.val (u8 7)),
  -- Clearing the code of a read-only one is illegal behaviour.
  globalCheck "global.err.set" #[gNamed "r" true tEU (some (.errUnionOk tEU (cU8 7)))]
    #[⟨0, tPU8, .errPayloadPtr true (gptr tPEU 0)⟩, ret 1 (cU8 0)] (.err .illegal),
  -- A pointer and a slice in an initial value point into other globals' blocks.
  globalCheck "global.ptr.init" #[gNamed "g" false tU8 (some (cU8 5)), gNamed "p" true tPU8 (some (gptr tPU8 0))]
    #[⟨0, tPU8, .load (gptr tPPU8 1)⟩, load 1 tU8 0, ret 2 (.inst 1)] (.val (u8 5)),
  globalCheck "global.slice.init"
    #[gNamed "s" true tSlice (some (.sliceConst tSlice (gptr tMany 1) (cIdx 4))), gLit tArr (gArr 1 2 3 4)]
    #[⟨0, tSlice, .load (gptr tPSlice 0)⟩, ⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 3)⟩, ret 2 (.inst 1)]
    (.val (u8 4)),
  -- The named globals come first; two literals share a block exactly when their bytes are equal.
  globalCheck "global.order" #[gLit tU8 (cU8 1), gNamed "g" false tU8 (some (cU8 2))]
    #[ret 0 (gptr tPU8 0)] (.val (.ptr ⟨some 1, 0⟩)),
  globalCheck "global.lit.shared" #[gLit tArr (gArr 1 2 3 4), gLit tArr (gArr 1 2 3 4)]
    #[⟨0, tBool, .cmp .eq (gptr tPArr 0) (gptr tPArr 1)⟩, ret 1 (.inst 0)] (.val (.bool true)),
  globalCheck "global.lit.distinct" #[gLit tArr (gArr 1 2 3 4), gLit tArr (gArr 1 2 3 5)]
    #[⟨0, tBool, .cmp .eq (gptr tPArr 0) (gptr tPArr 1)⟩, ret 1 (.inst 0)] (.val (.bool false)),
  -- Equal bytes of types with other alignments (`[4]u8` and `u32`) are two blocks.
  globalCheck "global.lit.align" #[gLit tArr (gArr 1 2 3 4), gLit tU32 (.int tU32 0x04030201)]
    #[⟨0, tBool, .cmp .eq (gptr tPArr 0) (gptr tPArr 1)⟩, ret 1 (.inst 0)] (.val (.bool false)),
  -- A literal that points to one before it: that one is placed first, so the pointer is final.
  globalCheck "global.lit.order" #[gLit tU8 (cU8 5), gLit tPU8 (gptr tPU8 0)]
    #[⟨0, tPU8, .load (gptr tPPU8 1)⟩, load 1 tU8 0, ret 2 (.inst 1)] (.val (u8 5)),
  -- Two pointer literals of equal form, to a constant before them and one after them: two blocks.
  globalCheck "global.lit.back"
    #[gLit tU8 (cU8 1), gLit tPU8 (gptr tPU8 0), gLit tPU8 (gptr tPU8 3), gLit tU8 (cU8 2)]
    #[⟨0, tPU8, .load (gptr tPPU8 2)⟩, load 1 tU8 0, ⟨2, tPU8, .load (gptr tPPU8 1)⟩, load 3 tU8 2,
      ret 4 (.inst 3)] (.val (u8 1)),
  -- A pointer under an optional, and a function's address: a block of its own that nothing reads. The type
  -- `tNoret` has no size, as a function's type has none in an export.
  globalCheck "global.optptr.init"
    #[gNamed "p" true tOptP (some (.optSome tOptP (gptr tPU8 1))), gNamed "x" true tU8 (some (cU8 5))]
    #[⟨0, tPU8, .load (gptr tPPU8 0)⟩, load 1 tU8 0, ret 2 (.inst 1)] (.val (u8 5)),
  -- Constants with a pointer in them as operands: a slice, and a pointer or a slice under an optional or in a
  -- union. Each part has a value of its own type only, and a pointer into a global needs the global's block.
  globalCheck "const.slice" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[ret 0 (.sliceConst tSlice (gptr tMany 0 1) (cIdx 2))] (.val (.slice ⟨⟨some 0, 1⟩, 2⟩)),
  globalCheck "const.slice.item" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[⟨0, tU8, .sliceElemVal (.sliceConst tSlice (gptr tMany 0 1) (cIdx 2)) (cIdx 1)⟩, ret 1 (.inst 0)] (.val (u8 3)),
  globalCheck "const.slice.empty" #[] #[ret 0 (.sliceConst tSlice (.ptrInt tMany 1) (cIdx 0))]
    (.val (.slice ⟨⟨none, 1⟩, 0⟩)),
  globalCheck "const.slice.type" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[ret 0 (.sliceConst tMany (gptr tMany 0) (cIdx 2))] .stuck,
  globalCheck "const.slice.len.undef" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[ret 0 (.sliceConst tSlice (gptr tMany 0) (.undef tU64))] .stuck,
  globalCheck "const.opt.ptr" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[ret 0 (.optSome tOptP (gptr tPU8 0 1))] (.val (.optSome (.ptr ⟨some 0, 1⟩))),
  globalCheck "const.opt.slice" #[gNamed "t" true tArr (some (gArr 1 2 3 4))]
    #[ret 0 (.optSome tOptSl (.sliceConst tSlice (gptr tMany 0) (cIdx 4)))] (.val (.optSome (.slice ⟨⟨some 0, 0⟩, 4⟩))),
  globalCheck "const.opt.type" #[] #[ret 0 (.optSome tU8 (cU8 1))] .stuck,
  globalCheck "const.ptr.part.type" #[gNamed "g" false tU8 (some (cU8 2))]
    #[ret 0 (.optSome tOptP (gptr tSlice 0))] .stuck,
  ⟨"const.ptr.part.unassigned", exec (fnG #[gNamed "g" false tU8 (some (cU8 2))]
    #[ret 0 (.optSome tOptP (gptr tPU8 0))]) [], .stuck⟩,
  ⟨"const.union.ptr", execG { ufn #[] #[⟨0, tPU8, .structFieldVal (.unionVal unPUn 0 (gptr tPU8 0)) 0⟩, load 1 tU8 0,
    ret 2 (.inst 1)] with globals := #[gNamed "g" true tU8 (some (cU8 7))] }, .val (u8 7)⟩,
  globalCheck "global.func.distinct" #[gNamed "f" true tNoret (some (.func "f" false)), gNamed "h" true tNoret (some (.func "h" false))]
    #[⟨0, tBool, .cmp .eq (gptr tPU8 0) (gptr tPU8 1)⟩, ret 1 (.inst 0)] (.val (.bool false)),
  globalCheck "global.func.load" #[gNamed "f" true tNoret (some (.func "f" false))]
    #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)] undet,
  ⟨"global.func.of.block", pure (.bool (match withGlobals { funcs := #[fnG #[gNamed "x" false tU8 (some (cU8 1)),
      gNamed "f" true tNoret (some (.func "f" false))] #[]] } with
    | .ok s => [0, 1, 2].map s.prog.funcOfBlock? == [none, some "f", none]
    | .error _ => false)), .val (.bool true)⟩,
  -- An `extern` global has the environment's value, of its type; its pointer can lead to external storage.
  ⟨"global.extern", execG (fnG #[gExt tU8] #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)]) [] (gives (u8 6)),
    .val (u8 6)⟩,
  ⟨"global.extern.unknown", execG (fnG #[gExt tU8] #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)]), .stuck⟩,
  ⟨"global.extern.type", execG (fnG #[gExt tU8] #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)]) [] (gives (u32 6)),
    .stuck⟩,
  ⟨"global.extern.storage", execG (fnG #[gExt tPU8] #[⟨0, tPU8, .load (gptr tPPU8 0)⟩, load 1 tU8 0, ret 2 (.inst 1)])
    [] (gives (.ptr ⟨some 1, 0⟩) [{ bytes := #[.int 8], align := 1, writable := false }]), .val (u8 8)⟩,
  -- `runtime_nav_ptr`: the main thread's instance of a `threadlocal` global, which keeps a store.
  globalCheck "global.tls" #[gTls "g" tU8 (cU8 2)] #[⟨0, tPU8, .runtimeNavPtr 0⟩, load 1 tU8 0, ret 2 (.inst 1)]
    (.val (u8 2)),
  globalCheck "global.tls.store" #[gTls "g" tU8 (cU8 2)] #[⟨0, tPU8, .runtimeNavPtr 0⟩, store 1 0 (cU8 3),
    ⟨2, tPU8, .runtimeNavPtr 0⟩, load 3 tU8 2, ret 4 (.inst 3)] (.val (u8 3)),
  globalCheck "global.tls.plain" #[gNamed "g" false tU8 (some (cU8 2))]
    #[⟨0, tPU8, .runtimeNavPtr 0⟩, load 1 tU8 0, ret 2 (.inst 1)] .stuck,
  -- No constant points into a `threadlocal` global: not an operand, not a part of an initial value.
  globalCheck "global.tls.const" #[gTls "g" tU8 (cU8 2)] #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)] .stuck,
  globalCheck "global.tls.init" #[gTls "g" tU8 (cU8 2), gNamed "p" true tPU8 (some (gptr tPU8 0))]
    #[⟨0, tPU8, .load (gptr tPPU8 1)⟩, ret 1 (cU8 0)] .stuck,
  -- A global without bytes keeps its place and takes the ones that point into it, no others.
  globalCheck "global.none.other" #[gNamed "x" false tU8 none, gNamed "y" false tU8 (some (cU8 4))]
    #[⟨0, tU8, .load (gptr tPU8 1)⟩, ret 1 (.inst 0)] (.val (u8 4)),
  globalCheck "global.none.size" #[gExt tNoret, gNamed "y" false tU8 (some (cU8 4))]
    #[⟨0, tU8, .load (gptr tPU8 1)⟩, ret 1 (.inst 0)] (.val (u8 4)),
  globalCheck "global.none.order" #[gNamed "x" false tU8 none, gNamed "y" false tU8 (some (cU8 4))]
    #[ret 0 (gptr tPU8 1)] (.val (.ptr ⟨some 1, 0⟩)),
  globalCheck "global.none.reach" #[gNamed "x" false tU8 none, gNamed "p" true tPU8 (some (gptr tPU8 0)),
      gNamed "q" true tPPU8 (some (gptr tPPU8 1))]
    #[ret 0 (gptr tPPU8 2)] .stuck,
  -- Fail closed: a pointer constant of a type that is no plain pointer, literals that point into
  -- each other, a global without an initial value and an initial value of another type.
  globalCheck "global.ptr.type" #[gNamed "g" false tU8 (some (cU8 2))] #[ret 0 (gptr tSlice 0)] .stuck,
  -- A global that never went through `withGlobals` has no block: its pointer constant has no
  -- value (never block 0).
  ⟨"global.unassigned", exec (fnG #[gNamed "g" false tU8 (some (cU8 2))]
    #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)]) [], .stuck⟩,
  globalCheck "global.lit.cycle" #[gLit tPU8 (gptr tPU8 1), gLit tPU8 (gptr tPU8 0)]
    #[⟨0, tPU8, .load (gptr tPPU8 0)⟩, load 1 tU8 0, ret 2 (.inst 1)] .stuck,
  globalCheck "global.noinit" #[gNamed "g" false tU8 none]
    #[⟨0, tU8, .load (gptr tPU8 0)⟩, ret 1 (.inst 0)] .stuck,
  globalCheck "global.init.type" #[gNamed "g" false tU32 (some (.bool true))]
    #[⟨0, tU32, .load (gptr tPU32 0)⟩, ret 1 (.inst 0)] .stuck]

/-! ## Names, slices with a sentinel, and casts of errors -/

/-- `f(a) = (op a)[k]`: a byte of the name that `op` gives. -/
def nameByte (pt : TyId) (op : Val → Op) (k : Int) (t : TyId := tName) : Func :=
  fn #[pt] #[⟨1, t, op (.inst 0)⟩, ⟨2, tU8, .sliceElemVal (.inst 1) (cIdx k)⟩, ret 3 (.inst 2)]

/-- `f(a) = (op a).len`. -/
def nameLen (pt : TyId) (op : Val → Op) : Func :=
  fn #[pt] #[⟨1, tName, op (.inst 0)⟩, ⟨2, tU64, .sliceLen (.inst 1)⟩, ret 3 (.inst 2)]

/-- `f` with the error numbering `A = 1`, `B = 2`, `C = 3`. -/
def numbered (f : Func) : Func := { f with errorTable := some #["A", "B", "C"] }

def nameChecks : List Check := [
  -- `@tagName`: "red", "yellow", "green", each with a 0 after it.
  ⟨"name.tag.len", execG (nameLen tL .tagName) [u8 1], .val (u64 6)⟩,
  ⟨"name.tag.first", execG (nameByte tL .tagName 0) [u8 0], .val (u8 114)⟩,
  ⟨"name.tag.later", execG (nameByte tL .tagName 0) [u8 2], .val (u8 103)⟩,
  ⟨"name.tag.byte", execG (nameByte tL .tagName 5) [u8 1], .val (u8 119)⟩,
  ⟨"name.tag.sentinel", execG (nameByte tL .tagName 6) [u8 1], .val (u8 0)⟩,
  ⟨"name.tag.bounds", execG (nameByte tL .tagName 7) [u8 1], .err .illegal⟩,
  ⟨"name.tag.signed", execG (nameByte tPr .tagName 0) [i8 (-1)], .val (u8 108)⟩,
  -- A tag without a name (`C` is not exhaustive) is illegal behaviour: safe code checks before.
  ⟨"name.tag.open", execG (nameByte tC .tagName 0) [u8 1], .val (u8 119)⟩,
  ⟨"name.tag.unnamed", execG (nameLen tC .tagName) [u8 2], .err .illegal⟩,
  -- `@errorName`: an error that no error set of the program names has an unknown name.
  ⟨"name.err", execG (nameByte tSetABC .errorName 0) [.errName "C"], .val (u8 67)⟩,
  ⟨"name.err.len", execG (nameLen tAny .errorName) [.errName "B"], .val (u64 1)⟩,
  ⟨"name.err.sentinel", execG (nameByte tAny .errorName 1) [.errName "A"], .val (u8 0)⟩,
  ⟨"name.err.outside", execG (nameByte tAny .errorName 0) [.errName "Other"], .err .unspecified⟩,
  -- A name is read-only memory.
  ⟨"name.store", execG (fn #[tL] #[⟨1, tName, .tagName (.inst 0)⟩, ⟨2, tMany, .slicePtr (.inst 1)⟩,
    ⟨3, tPU8, .bitcast false (.inst 2)⟩, store 4 3 (cU8 1), ret 5 (cU8 0)]) [u8 0], .err .illegal⟩,
  -- No meaning: a result that is no slice, an operand that is no enum or error, and a function that
  -- never went through `withGlobals` (never block 0).
  ⟨"name.tag.type", execG (fn #[tL] #[⟨1, tMany, .tagName (.inst 0)⟩, ret 2 (cU8 0)]) [u8 0], .stuck⟩,
  ⟨"name.tag.int", execG (nameLen tU8 .tagName) [u8 0], .stuck⟩,
  ⟨"name.err.int", execG (nameLen tU8 .errorName) [u8 0], .stuck⟩,
  stuckOn "name.tag.unassigned" (nameLen tL .tagName) [u8 0],
  stuckOn "name.err.unassigned" (nameLen tAny .errorName) [.errName "A"],
  -- `[:0]const u8`: the sentinel is an item, the one after it is not. Cast to `[]u8` it is not.
  onBytes "slice.sentinel.elem" tName (fun p => .slice ⟨p, 3⟩) #[⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 3)⟩,
    ret 2 (.inst 1)] (.val (u8 40)),
  onBytes "slice.sentinel.elem.bounds" tName (fun p => .slice ⟨p, 2⟩)
    #[⟨1, tU8, .sliceElemVal (.inst 0) (cIdx 3)⟩, ret 2 (.inst 1)] (.err .illegal),
  onBytes "slice.sentinel.elem.ptr" tName (fun p => .slice ⟨p, 3⟩)
    #[⟨1, tPU8, .elemPtr (.inst 0) (cIdx 3)⟩, load 2 tU8 1, ret 3 (.inst 2)] (.val (u8 40)),
  onBytes "slice.sentinel.cast" tName (fun p => .slice ⟨p, 2⟩) #[⟨1, tSlice, .bitcast false (.inst 0)⟩,
    ⟨2, tU8, .sliceElemVal (.inst 1) (cIdx 1)⟩, ret 3 (.inst 2)] (.val (u8 20)),
  onBytes "slice.sentinel.cast.bounds" tName (fun p => .slice ⟨p, 2⟩) #[⟨1, tSlice, .bitcast false (.inst 0)⟩,
    ⟨2, tU8, .sliceElemVal (.inst 1) (cIdx 2)⟩, ret 3 (.inst 2)] (.err .illegal),
  onBytes "slice.sentinel.cast.opt" tName (fun p => .slice ⟨p, 2⟩) #[⟨1, tOptName, .bitcast false (.inst 0)⟩,
    ⟨2, tBool, .isNonNull (.inst 1)⟩, ret 3 (.inst 2)] (.val (.bool true)),
  stuckOn "slice.cast.of.opt" (un tOptSl tSlice (.bitcast false)) [.optNone],
  -- `@errorCast`: the same error, of the wider or the narrower set.
  good "err.cast.widen" (un tSet tSetABC (.bitcast false)) [.errName "B"] (.errName "B"),
  good "err.cast.any" (un tSet tAny (.bitcast false)) [.errName "B"] (.errName "B"),
  good "err.cast.narrow" (un tSetABC tSet (.bitcast false)) [.errName "B"] (.errName "B"),
  bad "err.cast.outside" (un tSetABC tSet (.bitcast false)) [.errName "C"] .illegal,
  bad "err.cast.any.outside" (un tAny tSet (.bitcast false)) [.errName "Other"] .illegal,
  -- An error union under a second id or into one with more errors; dropping an error has no cast.
  good "err.cast.union" (un tEU tEU2 (.bitcast false)) [.errOk (u8 7)] (.errOk (u8 7)),
  good "err.cast.union.err" (un tEU tEU2 (.bitcast false)) [.errErr "A"] (.errErr "A"),
  good "err.cast.union.widen" (un tEU tEUABC (.bitcast false)) [.errErr "A"] (.errErr "A"),
  stuckOn "err.cast.union.other" (un tEUABC tEU (.bitcast false)) [.errErr "A"],
  -- `@intFromError` and `@errorFromInt` on the numbering, which starts at 1.
  good "err.code.number" (numbered (un tSet tU16 (.bitcast false))) [.errName "B"] (.int false 16 2),
  bad "err.code.unnumbered" (numbered (un tAny tU16 (.bitcast false))) [.errName "Other"] .unspecified,
  stuckOn "err.code.no.table" (un tSet tU16 (.bitcast false)) [.errName "B"],
  stuckOn "err.code.width" (numbered (un tSet tU32 (.bitcast false))) [.errName "B"],
  good "err.of.code" (numbered (un tU16 tAny (.bitcast false))) [.int false 16 3] (.errName "C"),
  bad "err.of.code.zero" (numbered (un tU16 tAny (.bitcast false))) [.int false 16 0] .illegal,
  bad "err.of.code.past" (numbered (un tU16 tAny (.bitcast false))) [.int false 16 4] .illegal,
  bad "err.of.code.outside" (numbered (un tU16 tSet (.bitcast false))) [.int false 16 3] .illegal,
  stuckOn "err.of.code.no.table" (un tU16 tAny (.bitcast false)) [.int false 16 1],
  -- The check of `@errorFromInt` that a code is not past the last one.
  good "err.code.len.last" (numbered (un tU16 tBool .errorsLenLe)) [.int false 16 3] (.bool true),
  good "err.code.len.past" (numbered (un tU16 tBool .errorsLenLe)) [.int false 16 4] (.bool false),
  stuckOn "err.code.len.no.table" (un tU16 tBool .errorsLenLe) [.int false 16 1],
  stuckOn "err.code.len.width" (numbered (un tU32 tBool .errorsLenLe)) [u32 1]]

/-! ## C and `allowzero` pointers -/

def null : Value := .ptr Zig.Ptr.null

/-- The pointer to the third byte of `onBytes`, 30. -/
def third (p : Zig.Ptr) : Value := .ptr (p.elem 1 2)

/-- The `usize` constant whose two's complement value is -1. -/
def cMinus : Val := cIdx 18446744073709551615

/-- `f(p) = op(p)`, a pointer of the type `t` to a byte, then the load of the byte. -/
def viaPtr (t : TyId) (op : Op) : Array Inst := #[⟨1, t, op⟩, load 2 tU8 1, ret 3 (.inst 2)]

/-- `f(p) = op(p)` at the nullable pointer type `t`, then the null test of the result. -/
def viaNull (s t : TyId) (op : Op) : Func :=
  fn #[s] #[⟨1, t, op⟩, ⟨2, tBool, .isNull (.inst 1)⟩, ret 3 (.inst 2)]

/-- `f(p) = @ptrCast(p)` at the type `t`, then the null test of the result. -/
def castNull (s t : TyId) : Func := viaNull s t (.bitcast false (.inst 0))

/-! ## Pointers to a lane of a vector, and Sema's placeholder -/

/-- `*bool` to lane 1 of 4 as exported (a bit-pointer), to the runtime lane, `*u8` to lane 2 of a vector
with strided lanes (`normalize` cleared its host size), and `*bool` to a lane past the vector. -/
def laneTypes : Array Ty :=
  #[.ptr "one" false tBool, .ptr "one" false tBool, .ptr "one" false tU8, .ptr "one" false tBool]

def tLane1 : TyId := types.size
def tLaneRt : TyId := types.size + 1
def tLaneStr : TyId := types.size + 2
def tLane7 : TyId := types.size + 3

def laneLayouts : Array Layout := #[
  { ptrLayout 1 with vectorIndex := some 1, hostSize := 4 }, { ptrLayout 1 with runtimeLane := true, hostSize := 4 },
  { ptrLayout 1 with vectorIndex := some 2, stridedLanes := true }, { ptrLayout 1 with vectorIndex := some 7, hostSize := 4 }]

/-- `op %0` of the type `rt`, for a pointer `%0` of the type `base` and an index `%1`. -/
def laneFn (base rt : TyId) (op : Op) (more : Array Inst := #[]) (v : Val := .inst 2) : Func :=
  { fn #[base, tU64] (#[⟨2, rt, op⟩] ++ more ++ #[ret 9 v]) with
    types := types ++ laneTypes, layouts := layouts ++ laneLayouts }

def laneChecks : List Check :=
  let p : Zig.Ptr := ⟨some 0, 0⟩
  let args (i : Nat) : List Value := [.ptr p, u64 i]
  let cast : Op := .bitcast false (.inst 0)
  let item (i : Val) : Op := .elemPtr (.inst 0) i
  [ -- The value is the vector's address, and the type names the lane: 0.16.0's item pointer, 0.17.1's cast.
    good "lane.ptr" (laneFn tPV4B tLane1 (item (cIdx 1))) (args 0) (.ptr p),
    good "lane.ptr.type" (laneFn tPV4B tLane1 (item .void)) (args 0) (.ptr p),
    good "lane.cast" (laneFn tPV4B tLane1 cast) (args 0) (.ptr p),
    good "lane.ptr.strided" (laneFn tPV3U8s tLaneStr (item (cIdx 2))) (args 0) (.ptr p),
    -- Another lane than the type's, a lane past the vector, a pointer to another vector.
    stuckOn "lane.ptr.other" (laneFn tPV4B tLane1 (item (cIdx 2))) (args 0),
    stuckOn "lane.ptr.past" (laneFn tPV4B tLane7 (item .void)) (args 0),
    stuckOn "lane.ptr.vector" (laneFn tPV4U8 tLane1 (item .void)) (args 0),
    -- A runtime lane: the index is checked, and a cast does not know it.
    good "lane.ptr.runtime" (laneFn tPV4B tLaneRt (item (.inst 1))) (args 3) (.ptr p),
    bad "lane.ptr.runtime.bounds" (laneFn tPV4B tLaneRt (item (.inst 1))) (args 4) .illegal,
    stuckOn "lane.cast.runtime" (laneFn tPV4B tLaneRt cast) (args 0),
    -- The address is the vector's, and an access through the pointer is one to the lane that its type names.
    ⟨"lane.load", withBytes fun q => exec (laneFn tPV3U8s tLaneStr (item (cIdx 2)) #[⟨3, tU8, .load (.inst 2)⟩] (.inst 3))
      [.ptr q, u64 0], .val (u8 30)⟩,
    -- Sema's placeholder is an `undefined` pointer: an access through it is illegal behaviour.
    good "placeholder" (laneFn tPU8 tPU8 (.bitcast false (cIdx 0))) (args 0) (.ptr ⟨none, -1⟩),
    bad "placeholder.load" (laneFn tPU8 tPU8 (.bitcast false (cIdx 0)) #[⟨3, tU8, .load (.inst 2)⟩] (.inst 3)) (args 0)
      .illegal,
    good "placeholder.item" (laneFn tPU8 tPArr (.bitcast false (cIdx 0)) #[⟨3, tPU8, .elemPtr (.inst 2) (cIdx 1)⟩] (.inst 3))
      (args 0) (.ptr ⟨none, -1⟩),
    -- Another constant, and a pointer for which address zero is a value.
    stuckOn "placeholder.one" (laneFn tPU8 tPU8 (.bitcast false (cIdx 1))) (args 0),
    stuckOn "placeholder.nullable" (laneFn tPU8 tCP (.bitcast false (cIdx 0))) (args 0) ]

/-! ## Accesses through pointers whose type names the lane (`place?`)

The layouts are those that `normalize` computes (`lanePtrLayout`, `laneStrideLayout`). The bytes
`10, 20, 30, 40` are the 32-bit integer `0x281E140A` at little endian and `0x0A141E28` at big endian; the
expected lanes are their digits in base 512, from the low end up at little endian and down at big endian. -/

/-- `*u9` to lane `k` of 3 in the 4-byte host at bit `off`. -/
def laneBits (k off : Nat) : Layout :=
  { ptrLayout 1 with vectorIndex := some k, hostSize := 4, bitOffset := off, packedLanes := true }

/-- `*bool` to lane `k` of 4 in the 1-byte host at bit `off`. -/
def laneBool (k off : Nat) : Layout := { laneBits k off with hostSize := 1 }

def lpU9 : TyId := types.size

/-- `u9`, then the pointers: `*u9` at the bits 0, 9 and 18, `*bool` at the bits 1 and 2, `*u16` to lane 1 with
a stride (the vector's alignment 8), a `*u9` past its host, a volatile `*u9`, a `*u9` that `normalize` did not
see, and `*align(1:8:3) u8`. -/
def lpTypes : Array Ty := #[.int false 9] ++
  (#[lpU9, lpU9, lpU9, tBool, tBool, tU16, lpU9, lpU9, lpU9, tU8].map (.ptr "one" false ·))

def lpLayouts : Array Layout := #[{ size := some 2, align := some 2 }, laneBits 0 0, laneBits 1 9,
  laneBits 2 18, laneBool 1 1, laneBool 1 2,
  { ptrLayout 8 with vectorIndex := some 1, stridedLanes := true }, laneBits 3 27,
  { laneBits 0 0 with isVolatile := true }, { laneBits 1 9 with packedLanes := false },
  bitPtrLayout 3 8]

def lp (k : Nat) : TyId := types.size + k

def lpFn (dl : Dialect) (params : Array TyId) (body : Array Inst) : Func :=
  { fn params body with types := types ++ lpTypes, layouts := layouts ++ lpLayouts, dialect := dl }

def leD : Dialect := llvm .v0_17_1
/-- 0.16.0 accesses a packed host as its value bytes, without padding. -/
def beD16 : Dialect := { llvm .v0_16_0 with endian := .big }

/-- Load the type `c` through the pointer of the type `t` to the four bytes. -/
def lpLoad (name : String) (dl : Dialect) (t c : TyId) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => exec (lpFn dl #[t] #[load 1 c 0, ret 2 (.inst 1)]) [.ptr p], want⟩

/-- Store `v` through the pointer of the type `t`, then read byte `k` of the four. -/
def lpStore (name : String) (dl : Dialect) (t : TyId) (v : Val) (k : Nat) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => exec (lpFn dl #[t, tPU8] #[store 2 0 v, load 3 tU8 1, ret 4 (.inst 3)])
    [.ptr p, .ptr (p.elem 1 (BitVec.ofNat 64 k))], want⟩

/-- `lpLoad` of a `u8` in the 3-byte host, after a store of `b` to the first byte. -/
def lpHost (name : String) (dl : Dialect) (b : Nat) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => do
    Zig.store 1 p (BitVec.ofNat 8 b)
    exec (lpFn dl #[lp 10] #[load 1 tU8 0, ret 2 (.inst 1)]) [.ptr p], want⟩

/-- `f` on a pointer to eight bytes of alignment 8 with the `u16` `0x1234` at byte 2. -/
def lpCell (name : String) (body : Array Inst) (want : Outcome) : Check :=
  ⟨name, do
    let p ← Zig.allocStack 8 8
    Zig.store 2 (p.elem 2 1) (0x1234 : BitVec 16)
    exec (lpFn leD #[lp 6] body) [.ptr p], want⟩

/-- Load the item of `[1]*T` from memory, where it is the address of the four bytes, then the lane behind it.
`t`: the pointer type. -/
def lpHeld (name : String) (t : TyId) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => do
    let q ← Zig.allocStack 8 8
    Zig.store 8 q p
    let g := lpFn leD #[types.size + lpTypes.size + 1]
      #[load 1 (types.size + lpTypes.size) 0, ⟨2, t, .arrayElemVal (.inst 1) (cIdx 0)⟩, load 3 lpU9 2, ret 4 (.inst 3)]
    exec { g with
      types := g.types ++ #[.array 1 t false, .ptr "one" false (types.size + lpTypes.size)],
      layouts := g.layouts ++ #[{ size := some 8, align := some 8 }, ptrLayout 8] } [.ptr q], want⟩

def lanePlaceChecks : List Check := [
  lpHeld "place.lane.held" (lp 2) (.val (pkInt 9 266)),
  lpHeld "place.lane.held.volatile" (lp 8) .stuck,
  lpLoad "place.lane.low" leD (lp 1) lpU9 (.val (pkInt 9 10)),
  lpLoad "place.lane.mid" leD (lp 2) lpU9 (.val (pkInt 9 266)),
  lpLoad "place.lane.high" leD (lp 3) lpU9 (.val (pkInt 9 7)),
  lpLoad "place.lane.big.low" big (lp 1) lpU9 (.val (pkInt 9 40)),
  lpLoad "place.lane.big.mid" big (lp 2) lpU9 (.val (pkInt 9 15)),
  lpLoad "place.lane.big.high" big (lp 3) lpU9 (.val (pkInt 9 133)),
  lpLoad "place.lane.bool" leD (lp 4) tBool (.val (.bool true)),
  lpLoad "place.lane.big.bool" big (lp 5) tBool (.val (.bool false)),
  -- A store writes the lane's bits and keeps the others: `0x281FFE0A` and `0x0A17FE28`.
  lpStore "place.lane.store" leD (lp 2) (.int lpU9 511) 1 (.val (u8 254)),
  lpStore "place.lane.store.keeps" leD (lp 2) (.int lpU9 511) 2 (.val (u8 31)),
  lpStore "place.lane.big.store" big (lp 2) (.int lpU9 511) 2 (.val (u8 254)),
  lpStore "place.lane.big.store.keeps" big (lp 2) (.int lpU9 511) 1 (.val (u8 23)),
  -- A value of another type than the lane's.
  lpStore "place.lane.store.type" leD (lp 2) (cU8 1) 1 .stuck,
  -- A cell at its stride: the alignment there is what the vector's leaves.
  lpCell "place.cell.load" #[load 1 tU16 0, ret 2 (.inst 1)] (.val (pkInt 16 0x1234)),
  lpCell "place.cell.store" #[store 1 0 (.int tU16 7), load 2 tU16 0, ret 3 (.inst 2)] (.val (pkInt 16 7)),
  -- A lane past the host, a volatile pointer, and a lane pointer that `normalize` did not see.
  lpLoad "place.lane.past" leD (lp 7) lpU9 .stuck,
  lpLoad "place.lane.volatile" leD (lp 8) lpU9 .stuck,
  lpLoad "place.lane.raw" leD (lp 9) lpU9 .stuck,
  -- A 3-byte host at big endian: its ABI integer from 0.17.1 on, whose padding is zero, else its three bytes.
  lpHost "place.host.padded" big 0 (.val (u8 30)),
  lpHost "place.host.padded.nonzero" big 1 (.err .unspecified),
  lpHost "place.host.unpadded" beD16 0 (.val (u8 20))]

/-! ## Addresses of other pointers, and `noreturn` as a part of a value -/

def ad (k : Nat) : TyId := types.size + k

/-- A function type, `*const fn` (no alignment in the export), `*volatile u32`, `[*]volatile u8`; `?noreturn`,
`*?noreturn`, `??noreturn`, `*??noreturn`; `E!noreturn`, `*E!noreturn`; `{ u8, ?noreturn }` and its pointer; a
pointer to a lane of a vector (`laneBits 1 9`), and a second `*const fn`; the optional of each `*const fn`. -/
def adTypes : Array Ty := #[
  .other "fn (u8) u8", .ptr "one" true (ad 0), .ptr "one" false tU32, .ptr "many" false tU8,
  .optional tNoret, .ptr "one" false (ad 4), .optional (ad 4), .ptr "one" false (ad 6),
  .errorUnion tSet tNoret, .ptr "one" false (ad 8), .struct "W" "auto" #[("a", tU8), ("n", ad 4)],
  .ptr "one" false (ad 10), .ptr "one" false tU8, .ptr "one" true (ad 0), .optional (ad 1), .optional (ad 13)]

def adLayouts : Array Layout := #[
  {}, { size := some 8, align := some 8 }, { ptrLayout 4 with isVolatile := true },
  { ptrLayout 1 with isVolatile := true }, { size := some 0, align := some 1 }, ptrLayout 1,
  { size := some 1, align := some 1 }, ptrLayout 1, { size := some 2, align := some 2 }, ptrLayout 2,
  { size := some 1, align := some 1, offsets := #[0, 1] }, ptrLayout 1, laneBits 1 9,
  { size := some 8, align := some 8 }, { size := some 8, align := some 8 }, { size := some 8, align := some 8 }]

def adFn (params : Array TyId) (body : Array Inst) (dl : Dialect := .ofVersion .v0_17_1) : Func :=
  { fn params body with types := types ++ adTypes, layouts := layouts ++ adLayouts, dialect := dl }

/-- `f(a) = (a : t)` from the type `s`. -/
def adCast (s t : TyId) (dl : Dialect := .ofVersion .v0_17_1) : Func :=
  adFn #[s] #[⟨1, t, .bitcast false (.inst 0)⟩, ret 2 (.inst 1)] dl

/-- An `alloc` of the pointer type `pt` (instruction 2 is its address) with the argument of type `t` stored, then
`rest` (ids from 4). -/
def adLocal (t pt : TyId) (rest : Array Inst) (dl : Dialect := .ofVersion .v0_17_1) : Func :=
  adFn #[t] (#[⟨1, pt, .alloc⟩, ⟨2, pt, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0)] ++ rest) dl

def adRound (t pt : TyId) : Func := adLocal t pt #[load 4 t 2, ret 5 (.inst 4)]

/-- Is the instruction `op` of the type `ty` on a `*volatile u32` outside the coverage? -/
def deviceOutside (name : String) (ty : TyId) (op : Op) (want : Bool) : Check :=
  let i : Inst := ⟨1, ty, op⟩
  ⟨s!"volatile.{name}", pure (.bool (!(shapeReasons (adFn #[ad 2] #[i]) (fun _ => false)
    (fun k => some (if k == 0 then ad 2 else ty)) i).isEmpty)), .val (.bool want)⟩

def addressChecks : List Check :=
  -- The coverage: an access through a `volatile` pointer is a device's, a use of its address is not.
  [deviceOutside "load.outside" tU32 (.load (.inst 0)) true,
    deviceOutside "store.outside" tVoid (.store (.inst 0) (.int tU32 1)) true,
    deviceOutside "item.outside" tU32 (.ptrElemVal (.inst 0) (cIdx 0)) true,
    deviceOutside "add.outside" (ad 2) (.ptrAdd false (.inst 0) (cIdx 1)) true,
    deviceOutside "address.inside" tU64 (.bitcast false (.inst 0)) false,
    deviceOutside "return.inside" tNoret (.ret (.inst 0)) false] ++
  let same (n : Int) : Value := .ptr ⟨none, n⟩
  let at' (arch : String) : Dialect := { llvm .v0_17_1 with arch }
  let arm := at' "aarch64"
  [ -- `@intFromPtr` of a pointer to a function, to a lane (the vector's address) and of a volatile one.
    good "addr.fn" (adCast (ad 1) tU64) [same 77] (u64 77),
    good "addr.lane" (adCast (ad 12) tU64) [same 77] (u64 77),
    good "addr.volatile" (adCast (ad 2) tU64) [same 76] (u64 76),
    good "addr.volatile.many" (adCast (ad 3) tU64) [same 77] (u64 77),
    bad "addr.fn.undefined" (adCast (ad 1) tU64) [same (-1)] .unspecified,
    -- To a pointer to a function: nothing to check where functions have no alignment, and no meaning where the
    -- alignment is not known (a profile without an architecture).
    good "cast.fn" (adCast tPU8 (ad 1) (at' "x86_64")) [same 77] (same 77),
    good "cast.fn.wasm32" (adCast tPU8 (ad 1) (at' "wasm32")) [same 77] (same 77),
    good "cast.fn.from.int" (adCast tU64 (ad 1) (at' "x86_64")) [u64 77] (same 77),
    bad "cast.fn.from.zero" (adCast tU64 (ad 1) (at' "x86_64")) [u64 0] .illegal,
    stuckOn "cast.fn.unknown" (adCast tPU8 (ad 1)) [same 76],
    -- Of a function's address to an aligned pointer: checked.
    good "cast.fn.to.data" (adCast (ad 1) tPU32) [same 76] (same 76),
    bad "cast.fn.to.data.misaligned" (adCast (ad 1) tPU32) [same 77] .illegal,
    -- Where functions are aligned, a misaligned address is illegal; a pointer to a function already promises it.
    good "cast.fn.aligned" (adCast tPU8 (ad 1) arm) [same 76] (same 76),
    bad "cast.fn.aligned.misaligned" (adCast tPU8 (ad 1) arm) [same 78] .illegal,
    good "cast.fn.aligned.s390x" (adCast tPU8 (ad 1) (at' "s390x")) [same 78] (same 78),
    bad "cast.fn.aligned.s390x.misaligned" (adCast tPU8 (ad 1) (at' "s390x")) [same 77] .illegal,
    good "cast.fn.aligned.mips64" (adCast tPU8 (ad 1) (at' "mips64")) [same 80] (same 80),
    bad "cast.fn.aligned.mips64.misaligned" (adCast tPU8 (ad 1) (at' "mips64")) [same 76] .illegal,
    good "cast.fn.aligned.int" (adCast tU64 (ad 1) arm) [u64 76] (same 76),
    bad "cast.fn.aligned.int.misaligned" (adCast tU64 (ad 1) arm) [u64 78] .illegal,
    good "cast.fn.aligned.fn" (adCast (ad 1) (ad 13) arm) [same 77] (same 77),
    good "cast.fn.aligned.to.data" (adCast (ad 1) tPU32 arm) [same 77] (same 77),
    -- An optional pointer to a function has the same alignment, on either side of a cast.
    good "cast.optfn.unwrap" (adCast tOptP (ad 1) arm) [.optSome (same 76)] (same 76),
    bad "cast.optfn.unwrap.misaligned" (adCast tOptP (ad 1) arm) [.optSome (same 78)] .illegal,
    bad "cast.optfn.unwrap.null" (adCast tOptP (ad 1) arm) [.optNone] .illegal,
    good "cast.optfn" (adCast tOptP (ad 14) arm) [.optSome (same 76)] (.optSome (same 76)),
    good "cast.optfn.null" (adCast tOptP (ad 14) arm) [.optNone] .optNone,
    bad "cast.optfn.misaligned" (adCast tOptP (ad 14) arm) [.optSome (same 78)] .illegal,
    good "cast.optfn.int" (adCast tU64 (ad 14) arm) [u64 76] (.optSome (same 76)),
    good "cast.optfn.int.null" (adCast tU64 (ad 14) arm) [u64 0] .optNone,
    bad "cast.optfn.int.misaligned" (adCast tU64 (ad 14) arm) [u64 78] .illegal,
    good "cast.optfn.wrap" (adCast tPU8 (ad 14) arm) [same 76] (.optSome (same 76)),
    bad "cast.optfn.wrap.misaligned" (adCast tPU8 (ad 14) arm) [same 78] .illegal,
    good "cast.optfn.fn" (adCast (ad 14) (ad 15) arm) [.optSome (same 76)] (.optSome (same 76)),
    good "cast.optfn.addr" (adCast (ad 14) tU64 arm) [.optSome (same 76)] (u64 76),
    -- The other targets of the export: 8 on mips64, 2 on s390x, none on x86_64 and wasm32.
    good "cast.optfn.mips64" (adCast tOptP (ad 14) (at' "mips64")) [.optSome (same 80)] (.optSome (same 80)),
    bad "cast.optfn.mips64.misaligned" (adCast tOptP (ad 14) (at' "mips64")) [.optSome (same 76)] .illegal,
    bad "cast.optfn.mips64.unwrap" (adCast tOptP (ad 1) (at' "mips64")) [.optSome (same 76)] .illegal,
    bad "cast.optfn.mips64.int" (adCast tU64 (ad 14) (at' "mips64")) [u64 76] .illegal,
    good "cast.optfn.s390x" (adCast tOptP (ad 14) (at' "s390x")) [.optSome (same 78)] (.optSome (same 78)),
    bad "cast.optfn.s390x.misaligned" (adCast tOptP (ad 14) (at' "s390x")) [.optSome (same 77)] .illegal,
    bad "cast.optfn.s390x.unwrap" (adCast tOptP (ad 1) (at' "s390x")) [.optSome (same 77)] .illegal,
    bad "cast.optfn.s390x.int" (adCast tU64 (ad 14) (at' "s390x")) [u64 77] .illegal,
    good "cast.optfn.x86_64" (adCast tOptP (ad 14) (at' "x86_64")) [.optSome (same 77)] (.optSome (same 77)),
    good "cast.optfn.x86_64.unwrap" (adCast tOptP (ad 1) (at' "x86_64")) [.optSome (same 77)] (same 77),
    good "cast.optfn.x86_64.int" (adCast tU64 (ad 14) (at' "x86_64")) [u64 77] (.optSome (same 77)),
    good "cast.optfn.wasm32" (adCast tOptP (ad 14) (at' "wasm32")) [.optSome (same 77)] (.optSome (same 77)),
    -- Where functions promise nothing, a cast of one to data is checked.
    bad "cast.optfn.to.data.misaligned" (adCast (ad 14) tOptP32 (at' "x86_64")) [.optSome (same 77)] .illegal,
    good "cast.optfn.to.data" (adCast (ad 14) tOptP32 (at' "x86_64")) [.optSome (same 76)] (.optSome (same 76)),
    -- No meaning where the alignment is not known.
    stuckOn "cast.optfn.unknown" (adCast tOptP (ad 14)) [.optSome (same 80)],
    stuckOn "cast.optfn.unknown.unwrap" (adCast tOptP (ad 1)) [.optSome (same 80)],
    stuckOn "cast.optfn.unknown.int" (adCast tU64 (ad 14)) [u64 80],
    -- To and from a `volatile` pointer: the address, with the check of the alignment. No access through one.
    good "cast.volatile" (adCast tPU32 (ad 2)) [same 76] (same 76),
    bad "cast.volatile.misaligned" (adCast tPU8 (ad 2)) [same 77] .illegal,
    good "cast.volatile.from.int" (adCast tU64 (ad 2)) [u64 76] (same 76),
    good "cast.volatile.back" (adCast (ad 2) tPU32) [same 76] (same 76),
    bad "cast.volatile.back.misaligned" (adCast (ad 3) tPU32) [same 77] .illegal,
    stuckOn "cast.volatile.nullable" (adCast tCP (ad 3)) [same 77],
    ⟨"load.volatile", withBytes fun p => exec (adFn #[ad 3] #[⟨1, tU8, .ptrElemVal (.inst 0) (cIdx 0)⟩,
      ret 2 (.inst 1)]) [.ptr p], .stuck⟩,
    ⟨"load.volatile.one", withBytes fun p => exec (adFn #[ad 2] #[load 1 tU32 0, ret 2 (.inst 1)]) [.ptr p], .stuck⟩,
    ⟨"store.volatile.one", withBytes fun p => exec (adFn #[ad 2] #[store 1 0 (.int tU32 1), ret 2 (cU8 0)])
      [.ptr p], .stuck⟩,
    -- `?noreturn` in memory: no bytes, always null; a payload cannot be made.
    good "never.opt" (adRound (ad 4) (ad 5)) [.optNone] .optNone,
    good "never.opt.isnull" (adLocal (ad 4) (ad 5) #[⟨4, tBool, .isNullPtr true (.inst 2)⟩, ret 5 (.inst 4)])
      [.optNone] (.bool true),
    good "never.opt.isnonnull" (adLocal (ad 4) (ad 5) #[⟨4, tBool, .isNullPtr false (.inst 2)⟩, ret 5 (.inst 4)])
      [.optNone] (.bool false),
    -- `??noreturn`: the flag is its one byte, before it nothing.
    good "never.opt.opt.null" (adRound (ad 6) (ad 7)) [.optNone] .optNone,
    good "never.opt.opt" (adRound (ad 6) (ad 7)) [.optSome .optNone] (.optSome .optNone),
    good "never.opt.opt.flag" (adLocal (ad 6) (ad 7) #[⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4,
      ret 6 (.inst 5)]) [.optSome .optNone] (u8 1),
    -- A field of no bytes.
    good "never.opt.field" (adRound (ad 10) (ad 11)) [two (u8 7) .optNone] (two (u8 7) .optNone),
    -- `E!noreturn`: the error's code alone; no error is no value.
    good "never.err" (adRound (ad 8) (ad 9)) [.errErr "B"] (.errErr "B"),
    good "never.err.iserr" (adLocal (ad 8) (ad 9) #[⟨4, tBool, .isErrPtr true (.inst 2)⟩, ret 5 (.inst 4)])
      [.errErr "A"] (.bool true),
    good "never.err.code" (adLocal (ad 8) (ad 9) #[⟨4, tSet, .errCodePtr (.inst 2)⟩, ret 5 (.inst 4)])
      [.errErr "A"] (.errName "A"),
    ⟨"never.err.zero", do
      let p ← Zig.allocStack 2 2
      Zig.store 2 p (0 : BitVec 16)
      exec (adFn #[ad 9] #[load 1 (ad 8) 0, ret 2 (.inst 1)]) [.ptr p], .err .illegal⟩ ]

/-! ## A store of a lane at a runtime index (`vector_store_elem`) -/

/-- `u9`; `@Vector(3, u9)` with its bits in one integer and a pointer to it; `@Vector(4, u16)` at its stride and
a pointer to it (alignment 8); `@Vector(3, u9)` without a lane layout and a pointer to it. -/
def rlFn (dl : Dialect) (params : Array TyId) (body : Array Inst) : Func :=
  { fn params body with
    types := types ++ #[.int false 9, .vector 3 types.size, .ptr "one" false (types.size + 1),
      .vector 4 tU16, .ptr "one" false (types.size + 3), .vector 3 types.size,
      .ptr "one" false (types.size + 5)],
    layouts := layouts ++ #[{ size := some 2, align := some 2 },
      { size := some 4, align := some 4, packedLanes := true }, ptrLayout 1,
      { size := some 8, align := some 8, stridedLanes := true }, ptrLayout 8,
      { size := some 4, align := some 4 }, ptrLayout 1],
    dialect := dl }

/-- Store 511 to lane `i` (an index of the type `t`) of the three `u9` lanes, then read byte `k` of the four. -/
def rlStore (name : String) (dl : Dialect) (i k : Nat) (want : Outcome) (w : Nat := 64) (vec : Nat := 2) : Check :=
  ⟨name, withBytes fun p => exec (rlFn dl #[types.size + vec, if w == 32 then tU32 else tU64, tPU8]
      #[⟨3, tVoid, .vectorStoreElem (.inst 0) (.inst 1) (.int types.size 511)⟩, load 4 tU8 2, ret 5 (.inst 4)])
    [.ptr p, .int false w (BitVec.ofNat w i), .ptr (p.elem 1 (BitVec.ofNat 64 k))], want⟩

/-- Store 7 to lane `i` of the four `u16` lanes `0x1111`, then read lane `k`. -/
def rlCell (name : String) (i k : Nat) (want : Outcome) : Check :=
  ⟨name, do
    let p ← Zig.allocStack 8 8
    Zig.store 8 p (0x1111111111111111 : BitVec 64)
    exec (rlFn leD #[types.size + 4, tU64, tPU16]
      #[⟨3, tVoid, .vectorStoreElem (.inst 0) (.inst 1) (.int tU16 7)⟩, load 4 tU16 2, ret 5 (.inst 4)])
      [.ptr p, u64 i, .ptr (p.elem 2 (BitVec.ofNat 64 k))], want⟩

def runtimeLaneChecks : List Check := [
  -- The bytes are those of the store through the pointer to lane 1 (`place.lane.store`).
  rlStore "lane.store.runtime" leD 1 1 (.val (u8 254)),
  rlStore "lane.store.runtime.keeps" leD 1 2 (.val (u8 31)),
  rlStore "lane.store.runtime.big" big 1 2 (.val (u8 254)),
  rlStore "lane.store.runtime.big.first" big 0 3 (.val (u8 40)),
  rlStore "lane.store.runtime.big.keeps" big 1 1 (.val (u8 23)),
  rlStore "lane.store.runtime.last" leD 2 3 (.val (u8 47)),
  rlStore "lane.store.runtime.past" leD 3 1 (.err .illegal),
  rlStore "lane.store.runtime.index32" { leD with arch := "wasm32", ptrBytes := 4 } 1 1 (.val (u8 254)) (w := 32),
  rlStore "lane.store.runtime.index.width" leD 1 1 .stuck (w := 32),
  rlStore "lane.store.runtime.layout" leD 1 1 .stuck (vec := 6),
  rlCell "lane.store.runtime.cell" 1 1 (.val (pkInt 16 7)),
  rlCell "lane.store.runtime.cell.keeps" 1 2 (.val (pkInt 16 0x1111)),
  rlCell "lane.store.runtime.cell.past" 4 1 (.err .illegal)]

/-- Slice `?[*]u8` (null, or the four bytes) to two items of the type `t`, then `rest`. -/
def optSlice (name : String) (null : Bool) (t : TyId) (rest : Array Inst) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => exec
    { fn #[types.size] (#[⟨1, t, .slice (.inst 0) (cIdx 2)⟩] ++ rest) with
      types := types.push (.optional tMany), layouts := layouts.push { size := some 8, align := some 8 } }
    [if null then .optNone else .optSome (.ptr p)], want⟩

def optSliceChecks : List Check :=
  let item (k : Int) : Array Inst :=
    #[⟨2, tSlice, .optPayload (.inst 1)⟩, ⟨3, tU8, .sliceElemVal (.inst 2) (cIdx k)⟩, ret 4 (.inst 3)]
  [ optSlice "slice.opt" false tOptSl (item 1) (.val (u8 20)),
    optSlice "slice.opt.bounds" false tOptSl (item 2) (.err .illegal),
    optSlice "slice.opt.null" true tOptSl #[⟨2, tBool, .isNull (.inst 1)⟩, ret 3 (.inst 2)] (.val (.bool true)),
    optSlice "slice.opt.plain" false tSlice #[ret 2 (cU8 0)] .stuck ]

/-- A slice made by `op` from a pointer of the type `s`, then its length. -/
def viaLen (s t : TyId) (op : Op) : Func :=
  fn #[s] #[⟨1, t, op⟩, ⟨2, tU64, .sliceLen (.inst 1)⟩, ret 3 (.inst 2)]

def nullChecks : List Check := [
  -- The null tests and the unwrap.
  good "null.const" (fn #[] #[⟨0, tBool, .isNull (.ptrNull tCP)⟩, ret 1 (.inst 0)]) [] (.bool true),
  stuckOn "null.const.plain" (fn #[] #[ret 0 (.ptrNull tPU8)]) [],
  -- A comptime address is a pointer without a block: a value, and no access through it.
  good "ptr.int.const" (fn #[] #[ret 0 (.ptrInt tPU8 4096)]) [] (.ptr ⟨none, 4096⟩),
  bad "ptr.int.load" (fn #[] #[⟨0, tU8, .load (.ptrInt tPU8 4096)⟩, ret 1 (.inst 0)]) [] .illegal,
  stuckOn "ptr.int.const.type" (fn #[] #[ret 0 (.ptrInt tU8 4096)]) [],
  good "null.is.c" (un tCP tBool .isNull) [null] (.bool true),
  good "null.is.allowzero" (un tAz tBool .isNull) [null] (.bool true),
  good "null.isnon" (un tCP tBool .isNonNull) [null] (.bool false),
  onBytes "null.is.pointer" tCP .ptr #[⟨1, tBool, .isNull (.inst 0)⟩, ret 2 (.inst 1)] (.val (.bool false)),
  onBytes "null.isnon.pointer" tCP .ptr #[⟨1, tBool, .isNonNull (.inst 0)⟩, ret 2 (.inst 1)] (.val (.bool true)),
  onBytes "null.unwrap" tCP .ptr (viaPtr tPU8 (.optPayload (.inst 0))) (.val (u8 10)),
  bad "null.unwrap.null" (un tCP tPU8 .optPayload) [null] .illegal,
  -- A load through a null pointer.
  onBytes "null.load" tCP .ptr #[load 1 tU8 0, ret 2 (.inst 1)] (.val (u8 10)),
  bad "null.load.null" (un tCP tU8 .load) [null] .illegal,
  -- The casts: to a pointer without address zero, to and from `?*T`, between nullable pointers.
  onBytes "null.cast.plain" tCP .ptr (viaPtr tPU8 (.bitcast false (.inst 0))) (.val (u8 10)),
  bad "null.cast.plain.null" (un tCP tPU8 (.bitcast false)) [null] .illegal,
  bad "null.cast.plain.allowzero" (un tAz tPU8 (.bitcast false)) [null] .illegal,
  good "null.cast.opt.null" (castNull tCP tOptP) [null] (.bool true),
  onBytes "null.cast.opt" tCP .ptr #[⟨1, tOptP, .bitcast false (.inst 0)⟩,
    ⟨2, tPU8, .optPayload (.inst 1)⟩, load 3 tU8 2, ret 4 (.inst 3)] (.val (u8 10)),
  good "null.cast.of.opt.null" (castNull tOptP tCP) [.optNone] (.bool true),
  onBytes "null.cast.of.opt" tOptP (fun p => .optSome (.ptr p)) (viaPtr tCP (.bitcast false (.inst 0)))
    (.val (u8 10)),
  good "null.cast.nullable" (castNull tAz tCP) [null] (.bool true),
  onBytes "null.cast.of.plain" tPU8 .ptr (viaPtr tCP (.bitcast false (.inst 0))) (.val (u8 10)),
  -- `@alignCast` checks the address of a pointer; `null` has none.
  onWords "null.cast.misaligned" tCP #[⟨1, tCP, .ptrAdd false (.inst 0) (cIdx 1)⟩,
    ⟨2, tCP32, .bitcast false (.inst 1)⟩, ret 3 (cU8 0)] (.err .illegal),
  good "null.cast.align.null" (castNull tOptP tCP32) [.optNone] (.bool true),
  -- `@ptrFromInt` and `@intFromPtr`.
  good "null.of.address" (castNull tU64 tCP) [u64 0] (.bool true),
  bad "null.of.address.plain" (un tU64 tPU8 (.bitcast false)) [u64 0] .illegal,
  bad "null.of.address.misaligned" (un tU64 tCP32 (.bitcast false)) [u64 2] .illegal,
  good "null.address" (un tCP tU64 (.bitcast false)) [null] (u64 0),
  -- Pointer arithmetic: the offset of a C pointer is signed, that of a many-item pointer is not.
  onBytes "null.add.signed" tCP third (viaPtr tCP (.ptrAdd false (.inst 0) cMinus)) (.val (u8 20)),
  onBytes "null.sub.signed" tCP third (viaPtr tCP (.ptrAdd true (.inst 0) cMinus)) (.val (u8 40)),
  onBytes "null.add.unsigned" tMany third (viaPtr tMany (.ptrAdd false (.inst 0) cMinus)) (.err .illegal),
  onBytes "null.elem.signed" tCP third #[⟨1, tU8, .ptrElemVal (.inst 0) cMinus⟩, ret 2 (.inst 1)]
    (.val (u8 20)),
  good "null.add.zero" (viaNull tCP tCP (.ptrAdd false (.inst 0) (cIdx 0))) [null] (.bool true),
  bad "null.add.one" (viaNull tCP tCP (.ptrAdd false (.inst 0) (cIdx 1))) [null] .illegal,
  -- Projections from address zero: to a nullable pointer it is a value, to another (Zig ≤0.15)
  -- illegal behaviour, at offset zero too.
  good "null.field" (viaNull tAzS tAz (.fieldPtr (.inst 0) 0)) [null] (.bool true),
  bad "null.field.plain" (un tAzS tPU8 (.fieldPtr · 0)) [null] .illegal,
  good "null.optpayload" (viaNull tAzOpt tAz (.optPayloadPtr false (.inst 0))) [null] (.bool true),
  bad "null.optpayload.plain" (un tAzOpt tPU8 (.optPayloadPtr false)) [null] .illegal,
  good "null.arrayslice" (viaLen tAzArr tAzSl (.arrayToSlice (.inst 0))) [null] (u64 4),
  bad "null.arrayslice.plain" (un tAzArr tSlice .arrayToSlice) [null] .illegal,
  onBytes "null.arrayslice.pointer" tAzArr .ptr #[⟨1, tSlice, .arrayToSlice (.inst 0)⟩,
    ⟨2, tU8, .sliceElemVal (.inst 1) (cIdx 3)⟩, ret 3 (.inst 2)] (.val (u8 40)),
  good "null.slice" (viaLen tCP tAzSl (.slice (.inst 0) (cIdx 0))) [null] (u64 0),
  bad "null.slice.plain" (viaLen tCP tSlice (.slice (.inst 0) (cIdx 0))) [null] .illegal,
  good "null.slice.ptr" (fn #[tCP] #[⟨1, tAzSl, .slice (.inst 0) (cIdx 0)⟩, ⟨2, tAz, .slicePtr (.inst 1)⟩,
    ⟨3, tBool, .isNull (.inst 2)⟩, ret 4 (.inst 3)]) [null] (.bool true),
  stuckOn "null.slice.ptr.plain" (fn #[tCP] #[⟨1, tAzSl, .slice (.inst 0) (cIdx 0)⟩,
    ⟨2, tPU8, .slicePtr (.inst 1)⟩, ret 3 (cU8 0)]) [null],
  -- Optional pointers: `null` is equal only to `null`.
  good "null.opt.eq.null" (bin tOptP tBool (.cmp .eq)) [.optNone, .optNone] (.bool true),
  good "null.opt.ne.null" (bin tOptP tBool (.cmp .ne)) [.optNone, .optNone] (.bool false),
  onBytes "null.opt.eq" tPU8 .ptr #[⟨1, tOptP, .wrapOptional (.inst 0)⟩,
    ⟨2, tBool, .cmp .eq (.inst 1) (.inst 1)⟩, ret 3 (.inst 2)] (.val (.bool true)),
  onBytes "null.opt.eq.some" tPU8 .ptr #[⟨1, tOptP, .wrapOptional (.inst 0)⟩,
    ⟨2, tBool, .cmp .eq (.inst 1) (.optNull tOptP)⟩, ret 3 (.inst 2)] (.val (.bool false)),
  onBytes "null.opt.ne.some" tPU8 .ptr #[⟨1, tOptP, .wrapOptional (.inst 0)⟩,
    ⟨2, tBool, .cmp .ne (.inst 1) (.optNull tOptP)⟩, ret 3 (.inst 2)] (.val (.bool true)),
  -- `?[*c]u8` has a flag: its payload can be address zero.
  good "null.opt.payload" (viaNull tCP tOptCP (.wrapOptional (.inst 0))) [null] (.bool false),
  -- In memory address zero is eight zero bytes, and reads back.
  good "null.mem" (fn #[tCP] #[⟨1, tPCP, .alloc⟩, ⟨2, tPCP, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0),
    load 4 tCP 2, ⟨5, tBool, .isNull (.inst 4)⟩, ret 6 (.inst 5)]) [null] (.bool true),
  good "null.mem.bytes" (fn #[tCP] #[⟨1, tPCP, .alloc⟩, ⟨2, tPCP, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0),
    ⟨4, tPU64, .bitcast false (.inst 2)⟩, load 5 tU64 4, ret 6 (.inst 5)]) [null] (u64 0),
  onBytes "null.mem.pointer" tCP .ptr #[⟨1, tPCP, .alloc⟩, ⟨2, tPCP, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), load 4 tCP 2, load 5 tU8 4, ret 6 (.inst 5)] (.val (u8 10)),
  good "null.mem.slice" (fn #[tCP] #[⟨1, tPAzSl, .alloc⟩, ⟨2, tPAzSl, .bitcast false (.inst 1)⟩,
    ⟨3, tAzSl, .slice (.inst 0) (cIdx 3)⟩, store 4 2 (.inst 3), load 5 tAzSl 2,
    ⟨6, tU64, .sliceLen (.inst 5)⟩, ret 7 (.inst 6)]) [null] (u64 3),
  -- Zero bytes from another store read back as it (for a plain pointer they are no pointer).
  good "null.mem.zero" (fn #[] #[⟨1, tPCP, .alloc⟩, ⟨2, tPCP, .bitcast false (.inst 1)⟩,
    ⟨3, tPU64, .bitcast false (.inst 2)⟩, store 4 3 (cIdx 0), load 5 tCP 2, ⟨6, tBool, .isNull (.inst 5)⟩,
    ret 7 (.inst 6)]) [] (.bool true),
  good "null.mem.slice.zero" (fn #[] #[⟨1, tPAzSl, .alloc⟩, ⟨2, tPAzSl, .bitcast false (.inst 1)⟩,
    ⟨3, tPU64, .bitcast false (.inst 2)⟩, store 4 3 (cIdx 0), ⟨5, tPU64, .sliceFieldPtr true (.inst 2)⟩,
    store 6 5 (cIdx 3), load 7 tAzSl 2, ⟨8, tU64, .sliceLen (.inst 7)⟩, ret 9 (.inst 8)]) [] (u64 3)]

/-! ## Atomic operations (`evalAtomic`, a body over `Zig.ConcM`)

The run of a concurrent body is a tree that stops where the scheduler answers. `pickRun c` answers
every choice of an atomic op with `c`: for a read `0` is the newest message and `1` the one before
it; the last option of a weak `cmpxchg` is the failure although the value matches. -/

abbrev AM := Zig.ConcM Empty

def pickTree {β : Type} (c : Nat) : {n : Nat} → Zig.CoN Empty β n → Option (Except Zig.Error β)
  | _, .leaf r => r
  | _, .sync (.pick _) m k => pickTree c (k c m)
  | _, .sync _ _ _ => none

def pickRun (c : Nat) (x : AM Value) : Zig.MemM Value := fun m => ExceptT.mk (pickTree c (x 8 m))

def execA (c : Nat) (f : Func) (args : List Value) : Zig.MemM Value :=
  pickRun c (execFunc (M := AM) { funcs := #[] } (fun _ _ => Zig.ConcM.liftMem (StateT.lift Sem.stuck)) f args)

def at' (n : Nat) : TyId := types.size + n
def tPK : TyId := at' 0
def tOptK : TyId := at' 1
def tOptB : TyId := at' 2
def tOptOptP : TyId := at' 3
def tI12 : TyId := at' 4
def tPI12 : TyId := at' 5
def tOptU7 : TyId := at' 6
def atPI8 : TyId := at' 7
def tOptU32 : TyId := at' 8
def tH : TyId := at' 9
def tPH : TyId := at' 10
def tOptH : TyId := at' 11

/-- `*K` (`K = packed struct { a: u8 }`), `?K`, `?bool`, `??*u8`, `i12`, `*i12`, `?u7`, `*i8`, `?u32`,
`H = packed struct { a: u8, b: u8 }`, `*H` and `?H`. -/
def atTypes : Array Ty := #[
  .ptr "one" false tK, .optional tK, .optional tBool, .optional tOptP, .int true 12,
  .ptr "one" false tI12, .optional tU7, .ptr "one" false tI8, .optional tU32,
  .struct "H" "packed" #[("a", tU8), ("b", tU8)], .ptr "one" false tH, .optional tH]

def atLayouts : Array Layout := #[
  ptrLayout 1, { size := some 2, align := some 1 }, { size := some 2, align := some 1 },
  { size := some 16, align := some 8 }, { size := some 2, align := some 2 }, ptrLayout 2,
  { size := some 2, align := some 1 }, ptrLayout 1, { size := some 8, align := some 4 },
  { size := some 2, align := some 2 }, ptrLayout 2, { size := some 4, align := some 2 }]

def afn (params : Array TyId) (body : Array Inst) (d : Dialect := llvm .v0_17_1) : Func :=
  { fn params body with types := types ++ atTypes, layouts := layouts ++ atLayouts, dialect := d }

/-- A big-endian target. -/
def beD : Dialect := { llvm .v0_17_1 with endian := .big }

def x86D : Dialect := { Dialect.ofVersion .v0_17_1 with arch := "x86_64", backend := "stage2_x86_64" }

/-- `f(p)` with `p` of the type `pt`, the pointer to a block that starts with `bytes`. -/
def onCell (name : String) (pt : TyId) (bytes : List Nat) (body : Array Inst) (want : Outcome)
    (pick : Nat := 0) (d : Dialect := llvm .v0_17_1) : Check :=
  ⟨name, do
    let p ← Zig.allocStack 8 8
    for (b, i) in bytes.zipIdx do Zig.store 1 (p.elem 1 (BitVec.ofNat 64 i)) (BitVec.ofNat 8 b)
    execA pick (afn #[pt] body d) [.ptr p], want⟩

/-- The value of `op` at the type `t`. -/
def valueOf (t : TyId) (op : Op) : Array Inst := #[⟨1, t, op⟩, ret 2 (.inst 1)]

/-- Byte `k` of the cell after `op`. -/
def byteAfter (t : TyId) (op : Op) (k : Nat) : Array Inst :=
  #[⟨1, t, op⟩, ⟨2, tMany, .bitcast false (.inst 0)⟩, ⟨3, tU8, .ptrElemVal (.inst 2) (cIdx k)⟩,
    ret 4 (.inst 3)]

def aLoad (o : AtomicOrder := .seqCst) : Op := .atomicLoad (.inst 0) o
def aStore (v : Val) (o : AtomicOrder := .seqCst) : Op := .atomicStore (.inst 0) v o
def aRmw (op : RmwOp) (v : Val) (o : AtomicOrder := .seqCst) : Op := .atomicRmw op o (.inst 0) v
def aCas (weak : Bool) (x y : Val) (s : AtomicOrder := .seqCst) (l : AtomicOrder := .seqCst) : Op :=
  .cmpxchg weak (.inst 0) x y s l

/-- `H{ .a = 3, .b = 4 }`. -/
def hh : Val := .agg tH #[cU8 3, cU8 4]

/-- An `atomic_rmw` on a byte `a` with the operand `b`: the old value is the result, `want` is in
the cell. -/
def rmwRow (label : String) (op : RmwOp) (pt t : TyId) (a b : Int) (old : Value) (want : Nat) : List Check := [
  onCell s!"atomic.rmw.{label}.old" pt [(a % 256).toNat] (valueOf t (aRmw op (.int t b))) (.val old),
  onCell s!"atomic.rmw.{label}" pt [(a % 256).toNat] (byteAfter t (aRmw op (.int t b)) 0) (.val (u8 want))]

/-- A pointer cell of the type `ct` and a byte 10 with a pointer `q` to it; `body` has the cell as `%0`
and `q` as `%1`. The cell starts as `init q`. -/
def onPtrCell (name : String) (ct : TyId) (init : Zig.Ptr → Option Zig.Ptr) (body : Array Inst)
    (want : Outcome) (pick : Nat := 0) (d : Dialect := llvm .v0_17_1) : Check :=
  ⟨name, withBytes fun q => do
    let p ← Zig.allocStack 8 8
    Zig.store 8 p (init q)
    execA pick (afn #[ct, tPU8] body d) [.ptr p, .ptr q], want⟩

/-- The byte at the pointer that `op` gives (type `t`), after `op`. -/
def thenByte (t : TyId) (op : Op) : Array Inst := #[⟨2, t, op⟩, load 3 tU8 2, ret 4 (.inst 3)]

/-- As `thenByte` for `?*u8`. -/
def thenOptByte (op : Op) : Array Inst :=
  #[⟨2, tOptP, op⟩, ⟨3, tPU8, .optPayload (.inst 2)⟩, load 4 tU8 3, ret 5 (.inst 4)]

/-- The null test of the value of `op` at the optional type `t`. -/
def thenNull (t : TyId) (op : Op) : Array Inst :=
  #[⟨2, t, op⟩, ⟨3, tBool, .isNull (.inst 2)⟩, ret 4 (.inst 3)]

/-- `f(data, flag)` on two threads: the child runs `w` and then this thread `r`, on two `u32` zeros. -/
def twoThreads (name : String) (w r : Array Inst) (want : Outcome) (pick : Nat := 0) : Check :=
  ⟨name, do
    let p ← Zig.allocStack 8 8
    Zig.store 4 p (0 : BitVec 32)
    Zig.store 4 (p.elem 4 1) (0 : BitVec 32)
    let args := [.ptr p, .ptr (p.elem 4 1)]
    let me := (← get).current
    let child ← Zig.Thread.fork
    modify fun m => { m with current := child }
    discard <| execA 0 (afn #[tPU32, tPU32] w) args
    modify fun m => { m with current := me }
    execA pick (afn #[tPU32, tPU32] r) args, want⟩

def cU32 (n : Int) : Val := .int tU32 n

/-- `data.* = 1`, then the op on `flag`. -/
def publish (t : TyId) (op : Op) : Array Inst := #[store 2 0 (cU32 1), ⟨3, t, op⟩, ret 4 (cU8 0)]

/-- The op on `flag`, then `data.*`. -/
def consume (t : TyId) (op : Op) : Array Inst := #[⟨2, t, op⟩, load 3 tU32 0, ret 4 (.inst 3)]

def flagLoad (o : AtomicOrder) : Op := .atomicLoad (.inst 1) o
def flagStore (o : AtomicOrder) : Op := .atomicStore (.inst 1) (cU32 1) o
def flagSwap (o : AtomicOrder) : Op := .atomicRmw .xchg o (.inst 1) (cU32 1)
/-- A successful exchange of 0 by 1, and a failing one of 5 by 6. -/
def flagCas (o : AtomicOrder) : Op := .cmpxchg false (.inst 1) (cU32 0) (cU32 1) o .monotonic
def flagMiss (o : AtomicOrder) : Op := .cmpxchg false (.inst 1) (cU32 5) (cU32 6) .monotonic o

def atomicChecks : List Check := [
  -- Load and store: the value, in the byte order of the target.
  onCell "atomic.load" tPU32 [1, 2, 3, 4] (valueOf tU32 (aLoad)) (.val (u32 0x04030201)),
  onCell "atomic.load.big" tPU32 [1, 2, 3, 4] (valueOf tU32 (aLoad)) (.val (u32 0x01020304)) 0 beD,
  onCell "atomic.load.unordered" tPU32 [1, 2, 3, 4] (valueOf tU32 (aLoad .unordered)) (.val (u32 0x04030201)),
  onCell "atomic.load.signed" tPI7 [0x7f] (valueOf tI7 (aLoad)) (.val (.int true 7 (BitVec.ofInt 7 (-1)))),
  onCell "atomic.store" tPU32 [0, 0, 0, 0] (byteAfter tVoid (aStore (cU32 0x04030201)) 0) (.val (u8 1)),
  onCell "atomic.store.big" tPU32 [0, 0, 0, 0] (byteAfter tVoid (aStore (cU32 0x04030201)) 0) (.val (u8 4)) 0 beD,
  onCell "atomic.store.unordered" tPU32 [0, 0, 0, 0] (byteAfter tVoid (aStore (cU32 0x04030201) .unordered) 1)
    (.val (u8 2)),
  onCell "atomic.store.width" tPU32 [0, 0, 0, 0] (valueOf tVoid (aStore (cU8 1))) .stuck,
  -- An integer with padding bits at a big-endian target: the low bits of its ABI integer.
  onCell "atomic.load.padded.big" tPU12 [0x01, 0x23] (valueOf tU12 (aLoad)) (.val (.int false 12 0x123)) 0 beD,
  onCell "atomic.store.padded.big" tPU12 [0, 0] (byteAfter tVoid (aStore (.int tU12 0x123)) 0) (.val (u8 1)) 0 beD,
  onCell "atomic.store.padded.big.signed" tPI12 [0, 0] (byteAfter tVoid (aStore (.int tI12 (-1))) 0)
    (.val (u8 255)) 0 beD,
  onCell "atomic.rmw.padded.big" tPU12 [0x01, 0x23] (valueOf tU12 (aRmw .add (.int tU12 1))) .stuck 0 beD,
  -- A `cmpxchg`, `.Max` and `.Min` compare the whole cell; a backend that does not mask returns it.
  onCell "atomic.padded.rmw" tPU7 [5] (valueOf tU7 (aRmw .add (.int tU7 1))) (.val (.int false 7 5)),
  onCell "atomic.padded.max" tPU7 [5] (valueOf tU7 (aRmw .max (.int tU7 1))) .stuck,
  onCell "atomic.padded.cas" tPU7 [5] (valueOf tOptU7 (aCas false (.int tU7 5) (.int tU7 1))) .stuck,
  onCell "atomic.padded.load.stage2" tPU7 [5] (valueOf tU7 (aLoad)) .stuck 0 x86D,
  onCell "atomic.padded.rmw.stage2" tPU7 [5] (valueOf tU7 (aRmw .add (.int tU7 1))) .stuck 0 x86D,
  -- `bool`, enum and packed struct: the value of the bits; an enum tag without a name is illegal.
  onCell "atomic.load.bool" tPBool [1] (valueOf tBool (aLoad)) (.val (.bool true)),
  onCell "atomic.store.bool" tPBool [0] #[⟨1, tVoid, aStore (.bool true)⟩, ⟨2, tBool, aLoad⟩, ret 3 (.inst 2)]
    (.val (.bool true)),
  -- A conservative edge of the model: the store defines one bit, and a plain load of a `bool` reads
  -- the whole byte. Native code gives `true`.
  onCell "atomic.store.bool.plain.load" tPBool [0] #[⟨1, tVoid, aStore (.bool true)⟩, load 2 tBool 0,
    ret 3 (.inst 2)] (.err .unspecified),
  onCell "atomic.xchg.bool" tPBool [1] (valueOf tBool (aRmw .xchg (.bool false))) (.val (.bool true)),
  onCell "atomic.or.bool" tPBool [1] (valueOf tBool (aRmw .or (.bool false))) .stuck,
  onCell "atomic.cas.bool" tPBool [1] (valueOf tOptB (aCas false (.bool false) (.bool true)))
    (.val (.optSome (.bool true))),
  onCell "atomic.load.enum" tPL [2] (valueOf tL (aLoad)) (.val (u8 2)),
  onCell "atomic.load.enum.unnamed" tPL [7] (valueOf tL (aLoad)) (.err .illegal),
  onCell "atomic.xchg.enum" tPL [2] (byteAfter tL (aRmw .xchg (.enumTag tL 1)) 0) (.val (u8 1)),
  onCell "atomic.add.enum" tPL [0] (valueOf tL (aRmw .add (.enumTag tL 1))) .stuck,
  onCell "atomic.load.packed" tPK [7] (valueOf tK (aLoad)) (.val (.ofList [u8 7])),
  onCell "atomic.load.packed.unordered" tPK [7] (valueOf tK (aLoad .unordered)) (.val (.ofList [u8 7])),
  onCell "atomic.store.packed" tPH [0, 0] (byteAfter tVoid (aStore hh) 0) (.val (u8 3)),
  onCell "atomic.store.packed.unordered" tPH [0, 0] (byteAfter tVoid (aStore hh .unordered) 0) (.val (u8 3)),
  -- The first field is the low byte: the second one in memory at a big-endian target.
  onCell "atomic.load.packed.big" tPH [1, 2] (valueOf tH (aLoad)) (.val (.ofList [u8 2, u8 1])) 0 beD,
  onCell "atomic.load.packed.unordered.big" tPH [1, 2] (valueOf tH (aLoad .unordered))
    (.val (.ofList [u8 2, u8 1])) 0 beD,
  onCell "atomic.store.packed.big" tPH [0, 0] (byteAfter tVoid (aStore hh) 0) (.val (u8 4)) 0 beD,
  onCell "atomic.store.packed.unordered.big" tPH [0, 0] (byteAfter tVoid (aStore hh .unordered) 0)
    (.val (u8 4)) 0 beD,
  onCell "atomic.add.packed.big" tPH [1, 2] (byteAfter tH (aRmw .add hh) 0) (.val (u8 5)) 0 beD,
  onCell "atomic.cas.packed.big" tPH [4, 3] (byteAfter tOptH (aCas false hh (.agg tH #[cU8 9, cU8 8])) 0)
    (.val (u8 8)) 0 beD,
  onCell "atomic.cas.weak.packed.big" tPH [4, 3] (valueOf tOptH (aCas true hh hh))
    (.val (.optSome (.ofList [u8 3, u8 4]))) 1 beD,
  onCell "atomic.add.packed" tPK [7] (byteAfter tK (aRmw .add (.agg tK #[cU8 3])) 0) (.val (u8 10)),
  -- `.Max` on a packed struct is that of its bits without a sign; not on the self-hosted backend.
  onCell "atomic.max.packed" tPK [200] (byteAfter tK (aRmw .max (.agg tK #[cU8 3])) 0) (.val (u8 200)),
  onCell "atomic.max.packed.stage2" tPK [200] (valueOf tK (aRmw .max (.agg tK #[cU8 3]))) .stuck 0 x86D,
  -- `cmpxchg`: `null` on success, else the value read.
  onCell "atomic.cas.hit" tPU8 [5] (valueOf tOpt (aCas false (cU8 5) (cU8 9))) (.val .optNone),
  onCell "atomic.cas.hit.cell" tPU8 [5] (byteAfter tOpt (aCas false (cU8 5) (cU8 9)) 0) (.val (u8 9)),
  onCell "atomic.cas.miss" tPU8 [6] (valueOf tOpt (aCas false (cU8 5) (cU8 9))) (.val (.optSome (u8 6))),
  onCell "atomic.cas.miss.cell" tPU8 [6] (byteAfter tOpt (aCas false (cU8 5) (cU8 9)) 0) (.val (u8 6)),
  -- The second option exists for the weak one only: it fails with the expected value.
  onCell "atomic.cas.weak.hit" tPU8 [5] (valueOf tOpt (aCas true (cU8 5) (cU8 9))) (.val .optNone),
  onCell "atomic.cas.weak.spurious" tPU8 [5] (valueOf tOpt (aCas true (cU8 5) (cU8 9))) (.val (.optSome (u8 5))) 1,
  onCell "atomic.cas.strong.spurious" tPU8 [5] (valueOf tOpt (aCas false (cU8 5) (cU8 9))) (.err .illegal) 1,
  onCell "atomic.cas.weak.packed.spurious" tPK [5] (valueOf tOptK (aCas true (.agg tK #[cU8 5]) (.agg tK #[cU8 9])))
    (.val (.optSome (.ofList [u8 5]))) 1,
  onCell "atomic.cas.strong.packed" tPK [5]
    (valueOf tOptK (aCas false (.agg tK #[cU8 5]) (.agg tK #[cU8 9]))) (.err .illegal) 1,
  -- Pointers: the message is the pointer; `null` of `?*T` is one.
  onPtrCell "atomic.ptr.load" tPPU8 some (thenByte tPU8 (aLoad)) (.val (u8 10)),
  onPtrCell "atomic.ptr.load.unordered" tPPU8 some (thenByte tPU8 (aLoad .unordered)) (.val (u8 10)),
  onPtrCell "atomic.ptr.store" tPPU8 (fun q => some (q.elem 1 1))
    (#[⟨2, tVoid, aStore (.inst 1)⟩, load 3 tPU8 0, load 4 tU8 3, ret 5 (.inst 4)]) (.val (u8 10)),
  onPtrCell "atomic.ptr.xchg" tPPU8 (fun q => some (q.elem 1 1)) (thenByte tPU8 (aRmw .xchg (.inst 1))) (.val (u8 20)),
  onPtrCell "atomic.ptr.add" tPPU8 some (thenByte tPU8 (aRmw .add (.inst 1))) .stuck,
  onPtrCell "atomic.ptr.cas.hit" tPPU8 some (thenNull tOptP (aCas false (.inst 1) (.inst 1))) (.val (.bool true)),
  onPtrCell "atomic.ptr.cas.miss" tPPU8 (fun q => some (q.elem 1 1)) (thenOptByte (aCas false (.inst 1) (.inst 1)))
    (.val (u8 20)),
  onPtrCell "atomic.ptr.cas.spurious" tPPU8 some (thenNull tOptP (aCas true (.inst 1) (.inst 1))) (.val (.bool false)) 1,
  onPtrCell "atomic.optptr.load" tPOptP some (thenOptByte (aLoad)) (.val (u8 10)),
  onPtrCell "atomic.optptr.load.null" tPOptP (fun _ => none) (thenNull tOptP (aLoad)) (.val (.bool true)),
  onPtrCell "atomic.optptr.store.null" tPOptP some
    (#[⟨2, tVoid, aStore (.optNull tOptP)⟩, load 3 tOptP 0, ⟨4, tBool, .isNull (.inst 3)⟩, ret 5 (.inst 4)])
    (.val (.bool true)),
  onPtrCell "atomic.optptr.xchg" tPOptP some (thenOptByte (aRmw .xchg (.optNull tOptP))) (.val (u8 10)),
  onPtrCell "atomic.optptr.cas.miss" tPOptP some (thenNull tOptOptP (aCas false (.optNull tOptP) (.optNull tOptP)))
    (.val (.bool false)),
  onPtrCell "atomic.optptr.cas.hit" tPOptP (fun _ => none)
    (thenNull tOptOptP (aCas false (.optNull tOptP) (.optNull tOptP))) (.val (.bool true)),
  onPtrCell "atomic.ptr.32bit" tPPU8 some (thenByte tPU8 (aLoad)) .stuck 0 { llvm .v0_17_1 with ptrBytes := 4 },
  -- No op: a float, a C pointer, a result of another type, an order that Sema rejects.
  onCell "atomic.float" tPF64 [0, 0, 0, 0, 0, 0, 0, 0] (valueOf tF64 (aLoad)) .stuck,
  onPtrCell "atomic.cptr" tPCP some (thenByte tCP (aLoad)) .stuck,
  onCell "atomic.load.type" tPU8 [1] (valueOf tI8 (aLoad)) .stuck,
  onCell "atomic.rmw.type" tPU8 [1] (valueOf tI8 (aRmw .add (cU8 1))) .stuck,
  onCell "atomic.cas.type" tPU8 [1] (valueOf tU8 (aCas false (cU8 1) (cU8 2))) .stuck,
  onCell "atomic.load.release" tPU8 [1] (valueOf tU8 (aLoad .release)) .stuck,
  onCell "atomic.store.acquire" tPU8 [1] (valueOf tVoid (aStore (cU8 1) .acquire)) .stuck,
  onCell "atomic.rmw.unordered" tPU8 [1] (valueOf tU8 (aRmw .add (cU8 1) .unordered)) .stuck,
  onCell "atomic.cas.fail.release" tPU8 [1] (valueOf tOpt (aCas false (cU8 1) (cU8 2) .seqCst .release)) .stuck,
  -- The orders. A release store that an acquire load reads orders the plain accesses to `data`;
  -- without either the read of `data` is a data race.
  twoThreads "atomic.order.pass" (publish tVoid (flagStore .release)) (consume tU32 (flagLoad .acquire))
    (.val (u32 1)),
  twoThreads "atomic.order.store.relaxed" (publish tVoid (flagStore .monotonic))
    (consume tU32 (flagLoad .acquire)) (.err .illegal),
  twoThreads "atomic.order.load.relaxed" (publish tVoid (flagStore .release))
    (consume tU32 (flagLoad .monotonic)) (.err .illegal),
  twoThreads "atomic.order.stale" (publish tVoid (flagStore .release)) (consume tU32 (flagLoad .acquire))
    (.err .illegal) 1,
  twoThreads "atomic.order.rmw" (publish tU32 (flagSwap .release)) (consume tU32 (flagSwap .acquire))
    (.val (u32 1)),
  twoThreads "atomic.order.rmw.both" (publish tU32 (flagSwap .acqRel)) (consume tU32 (flagSwap .acqRel))
    (.val (u32 1)),
  twoThreads "atomic.order.rmw.release.relaxed" (publish tU32 (flagSwap .acquire))
    (consume tU32 (flagSwap .acquire)) (.err .illegal),
  twoThreads "atomic.order.rmw.acquire.relaxed" (publish tU32 (flagSwap .release))
    (consume tU32 (flagSwap .release)) (.err .illegal),
  twoThreads "atomic.order.cas.success" (publish tOptU32 (flagCas .release)) (consume tU32 (flagLoad .acquire))
    (.val (u32 1)),
  twoThreads "atomic.order.cas.failure" (publish tOptU32 (flagCas .release))
    (consume tOptU32 (flagMiss .acquire)) (.val (u32 1)),
  twoThreads "atomic.order.cas.failure.relaxed" (publish tOptU32 (flagCas .release))
    (consume tOptU32 (flagMiss .monotonic)) (.err .illegal),
  -- A `seq_cst` load does not read a message older than the newest `seq_cst` one; an acquire load can.
  twoThreads "atomic.order.sc" #[⟨2, tVoid, flagStore .seqCst⟩, ret 3 (cU8 0)]
    #[⟨2, tU32, flagLoad .seqCst⟩, ret 3 (.inst 2)] (.err .illegal) 1,
  twoThreads "atomic.order.sc.acquire" #[⟨2, tVoid, flagStore .seqCst⟩, ret 3 (cU8 0)]
    #[⟨2, tU32, flagLoad .acquire⟩, ret 3 (.inst 2)] (.val (u32 0)) 1,
  -- A body over memory only has no atomic op.
  onBytes "atomic.sequential" tPU8 .ptr (valueOf tU8 (aLoad)) .stuck] ++
  -- `atomic_rmw`: the old value, and the new one in the cell.
  rmwRow "xchg" .xchg tPU8 tU8 12 10 (u8 12) 10 ++ rmwRow "add" .add tPU8 tU8 250 10 (u8 250) 4 ++
  rmwRow "sub" .sub tPU8 tU8 12 13 (u8 12) 255 ++ rmwRow "and" .and tPU8 tU8 12 10 (u8 12) 8 ++
  rmwRow "nand" .nand tPU8 tU8 12 10 (u8 12) 247 ++ rmwRow "or" .or tPU8 tU8 12 10 (u8 12) 14 ++
  rmwRow "xor" .xor tPU8 tU8 12 10 (u8 12) 6 ++ rmwRow "max" .max tPU8 tU8 200 3 (u8 200) 200 ++
  rmwRow "min" .min tPU8 tU8 200 3 (u8 200) 3 ++
  rmwRow "max.signed" .max atPI8 tI8 (-56) 3 (i8 (-56)) 3 ++
  rmwRow "min.signed" .min atPI8 tI8 (-56) 3 (i8 (-56)) 200

/-! ## Bound concurrent calls (`callValue`, `evalBound`)

Whole runs under the scheduler: `c.main` spawns `c.child`, both hand-written AIR, and the child is run
by the interpreter too (`SpawnTargets.task`). A check states the set of the outcomes over every
schedule and every choice of the environment, enumerated from the option counts of the runs. -/

/-- The spawn targets: `c.child` on its captured arguments, a thread of its own, a task of the group `g` or a task
of `Io.async` with the record `s`, and one that is no function here. -/
inductive ST where
  | child (g s : Option Zig.Ptr) (p : Zig.Ptr) (x : BitVec 32)
  | other
  deriving DecidableEq

/-- `res` is the result type of `c.child` for the tasks of `Io.async`. -/
@[instance_reducible] def childTargets (policy : Zig.SpawnPolicy) (res : Option ResultTy := none) : SpawnTargets ST := .ofTask policy
  (fun
    | .child _ _ p x => some ("c.child", [.ptr p, .int false 32 x, .handle .io])
    | .other => none)
  (childOf none none)
  (fun
    | .child g .. => g
    | .other => none)
  (fun g => childOf (some g) none)
  (some Zig.Os.Env.example)
  (fun
    | .child _ s .. => s
    | .other => none)
  (fun s => childOf none (some s))
  (fun name => if name == "c.child" then res else none)
where
  childOf (g s : Option Zig.Ptr) : String → List Value → Option ST
    | "c.child", [.ptr p, .int _ _ x, .handle .io] => some (.child g s p (x.setWidth 32))
    | _, _ => some .other

def tTh : TyId := at' 12
def tIo : TyId := at' 13
def tGroup : TyId := at' 14
def tPGroup : TyId := at' 15
def tEUTh : TyId := at' 16
def tCap : TyId := at' 17
def tHold : TyId := at' 25
def tPHold : TyId := at' 26
def tFut : TyId := at' 27
def tPFut : TyId := at' 28
def tFutE : TyId := at' 29
def tPFutE : TyId := at' 30
def tFutV : TyId := at' 31
def tPFutV : TyId := at' 32
def tFHold : TyId := at' 33
def tPFHold : TyId := at' 34

/-- `Thread`, `Io`, `Io.Group`, `*Io.Group`, `E!Thread`, the captured tuple `{ *u32, u32, Io }`, `*Thread`, `*Io`,
a pointer to the tuple, a packed struct of 32 bits (the flags of an OS row), `i32`, an enum of 32 bits with a
`_` and one without, `struct { g: Io.Group, x: u32 }`, `Io.Future` of a `u32`, an `E!u32` and `void`, and
`struct { f: Io.Future(u32), x: u32 }`, the last five each with a pointer to it. -/
def boundTypes : Array Ty := #[.thread, .io, .ioGroup, .ptr "one" false tGroup, .errorUnion tSet tTh,
  .tuple #[tPU32, tU32, tIo], .ptr "one" false tTh, .ptr "one" false tIo, .ptr "one" false tCap,
  .struct "Bits" "packed" #[("bits", tU32)], .int true 32,
  .enum "clockid_t" tU32 false #[("REALTIME", 0), ("MONOTONIC", 1)],
  .enum "Clock" tU32 true #[("REALTIME", 0), ("MONOTONIC", 1)],
  .struct "Hold" "auto" #[("g", tGroup), ("x", tU32)], .ptr "one" false tHold,
  .future tU32, .ptr "one" false tFut, .future tEU32, .ptr "one" false tFutE, .future tVoid, .ptr "one" false tFutV,
  .struct "FHold" "auto" #[("f", tFut), ("x", tU32)], .ptr "one" false tFHold]
def boundLayouts : Array Layout := #[{ size := some 8, align := some 8 }, { size := some 16, align := some 8 },
  { size := some 16, align := some 8 }, ptrLayout 8, { size := some 16, align := some 8 },
  { size := some 32, align := some 8, offsets := #[0, 8, 16] }, ptrLayout 8, ptrLayout 8, ptrLayout 8,
  { size := some 4, align := some 4 }, { size := some 4, align := some 4 },
  { size := some 4, align := some 4 }, { size := some 4, align := some 4 },
  { size := some 24, align := some 8, offsets := #[0, 16] }, ptrLayout 8,
  { size := some 16, align := some 8 }, ptrLayout 8, { size := some 16, align := some 8 }, ptrLayout 8,
  { size := some 8, align := some 8 }, ptrLayout 8,
  { size := some 24, align := some 8, offsets := #[0, 16] }, ptrLayout 8]

def bfn (name : String) (params : Array TyId) (body : Array Inst) (d : Dialect := llvm .v0_17_1)
    (io : IoModel := .std) : Func :=
  let f := afn params body d
  { f with name, types := f.types ++ boundTypes, layouts := f.layouts ++ boundLayouts, ioModel := io }

/-- A run of `c.main(p, g, io)` with the child's body `cb` and result type `cr` under the schedule `o`, and its
option counts, both functions with the globals `gs`. `p` is a `u32` 0 and `g` an `Io.Group.init`. The targets give
the child's result type changed by `res`, or none. A call of any other function gives the byte 9. -/
def wholeRun (policy : Zig.SpawnPolicy) (env : Zig.AsyncEnv) (d : Dialect) (io : IoModel)
    (cb mb : Array Inst) (gs : Array Global) (cr : TyId) (res : Option (ResultTy → ResultTy)) (o : Nat → Nat) : Outcome × Array Nat :=
  let main := { bfn "c.main" #[tPU32, tPGroup, tIo] mb d io with globals := gs }
  let child := { bfn "c.child" #[tPU32, tU32, tIo] cb d with globals := gs, ret := cr }
  let s := (withGlobals { funcs := #[main, child] }).toOption.getD ⟨{ funcs := #[] }, []⟩
  letI : SpawnTargets ST := childTargets policy (res.map (· (s.prog.funcs.getD 1 child).resultTy))
  let none' : Oracle (Zig.ConcM ST) := fun _ _ => Zig.ConcM.liftMem (StateT.lift Sem.stuck)
  let G : Oracle (Zig.ConcM ST) := fun name args =>
    if name == "c.child" then
      execFunc (M := Zig.ConcM ST) { funcs := #[] } none' (s.prog.funcs.getD 1 child) args
    else pure (u8 9)
  let dispatch : ST → Zig.ConcM ST Unit := fun t => threadStorage (tlsOf s.prog) (checkedTask s.prog t (runTask G t))
  let start : Zig.MemM (Zig.Ptr × Zig.Ptr) := do
    let p ← Zig.allocStack 4 4
    Zig.store 4 p (0 : BitVec 32)
    let g ← Zig.allocStack 16 8
    Zig.store 8 g Zig.IoGroup.init
    pure (p, g)
  match (start.run ((s.mem .fresh).getD {})).run with
  | some (.ok ((p, g), m)) =>
    let main := execFunc (M := Zig.ConcM ST) { funcs := #[] } G (s.prog.funcs.getD 0 main)
      [.ptr p, .ptr g, .handle .io]
    let (r, counts) := Zig.Sched.runTrace ⟨env, .available⟩ dispatch 40 o main m
    (match r with
      | some (.ok (v, _)) => .val v
      | some (.error e) => .err e
      | none => .stuck, counts)
  | _ => (.stuck, #[])

/-- The outcomes of `run` over every sequence of choices, depth first. -/
partial def sweep (run : (Nat → Nat) → Outcome × Array Nat) (choices : Array Nat := #[])
    (seen : List Outcome := []) : List Outcome :=
  let (r, counts) := run fun i => choices.getD i 0
  let seen := if seen.contains r then seen else r :: seen
  match (List.range counts.size).reverse.find? fun i => choices.getD i 0 + 1 < counts.getD i 0 with
  | some i => sweep run ((Array.range i).map (choices.getD · 0) |>.push (choices.getD i 0 + 1)) seen
  | none => seen

structure Whole where
  name : String
  main : Array Inst
  want : List Outcome
  child : Array Inst := #[]
  policy : Zig.SpawnPolicy := .available
  env : Zig.AsyncEnv := .any
  d : Dialect := llvm .v0_17_1
  io : IoModel := .std
  globals : Array Global := #[]
  cret : TyId := tU8
  res : Option (ResultTy → ResultTy) := some id

def Whole.passes (c : Whole) : Bool :=
  let got := sweep (wholeRun c.policy c.env c.d c.io c.child c.main c.globals c.cret c.res)
  got.all c.want.contains && c.want.all got.contains

def bcall (id : InstId) (t : TyId) (name : String) (args : Array Val) (worker : Option String := none) : Inst :=
  ⟨id, t, .call (.func name false worker) args⟩

/-- The captured arguments: `p`, 7 and `io`. -/
def capture (x : Val := cU32 7) : Inst := ⟨9, tCap, .aggregateInit #[.inst 0, x, .inst 2]⟩

/-- `%10 = Thread.spawn(config, c.child, .{ p, 7, io })`, `%11` its handle. The configuration is not
read: it is undefined here. -/
def spawn1 (cap : Inst := capture) (worker : Option String := some "c.child") : Array Inst := #[cap,
  bcall 10 tEUTh "Thread.spawn__anon_1" #[.undef tU8, .inst 9] worker]
def spawnI (cap : Inst := capture) (worker : Option String := some "c.child") : Array Inst :=
  spawn1 cap worker ++ #[⟨11, tTh, .errPayload (.inst 10)⟩]
def joinI (id : InstId) : Inst := bcall id tVoid "Thread.join" #[.inst 11]
/-- `return p.*` -/
def retCell : Array Inst := #[load 90 tU32 0, ret 91 (.inst 90)]
/-- `return` whether `%k` is an error. -/
def retIsErr (k : InstId) : Array Inst := #[⟨90, tBool, .isErr (.inst k)⟩, ret 91 (.inst 90)]
/-- The child's `p.* = x` with a release store. -/
def childStore : Array Inst := #[⟨10, tVoid, .atomicStore (.inst 0) (.inst 1) .release⟩]
def childRet : Array Inst := #[ret 99 (cU8 0)]
/-- `if (r is an error) p.* = x`. -/
def childIfErr (k : InstId) : Array Inst := #[⟨30, tBool, .isErr (.inst k)⟩,
  ⟨31, tNoret, .condBr (.inst 30) (#[store 32 0 (.inst 1)] ++ childRet) childRet⟩]

def groupCall (id : InstId) (t : TyId) (name : String) : Inst := bcall id t name #[.inst 1, .inst 2]
def groupTask (t : TyId) (name : String) (worker : String := "c.child") : Array Inst :=
  #[capture, bcall 10 t name #[.inst 1, .inst 2, .inst 9] (some worker)]
/-- A plain copy of the group's first word into a local. -/
def copyToken : Array Inst := #[⟨20, tPU64, .alloc⟩, ⟨21, tMany, .bitcast false (.inst 20)⟩,
  ⟨22, tSlice, .slice (.inst 21) (cIdx 8)⟩, ⟨23, tMany, .bitcast false (.inst 1)⟩,
  ⟨24, tSlice, .slice (.inst 23) (cIdx 8)⟩, ⟨25, tVoid, .memcpy false (.inst 22) (.inst 24)⟩]
/-- `Io.Group.init`. -/
def groupInitV : Val := .agg tGroup #[]
/-- A task of the group at `g`, then the await. -/
def groupAt (g : Val) : Array Inst := #[capture,
  bcall 10 tVoid "Io.Group.async__anon_5" #[g, .inst 2, .inst 9] (some "c.child"),
  bcall 11 tEUV "Io.Group.await" #[g, .inst 2]]
/-- `%20`: a local `Io.Group` in a block. -/
def groupLocal : Inst := ⟨20, tPGroup, .alloc⟩
def waitI (id : InstId) (t : TyId) (name : String) (v : Val) : Inst := bcall id t name #[.inst 2, .inst 0, v]
def wakeI (id : InstId) : Inst := bcall id tVoid "Io.futexWake__anon_4" #[.inst 2, .inst 0, cU32 1]
def ok3 : Array Inst := #[ret 91 (cU8 3)]
/-- `if (r is an error) return true; <rest>; return false`. -/
def isErrOr (k : InstId) (rest : Array Inst) : Array Inst := #[⟨30, tBool, .isErr (.inst k)⟩,
  ⟨31, tNoret, .condBr (.inst 30) #[ret 32 (.bool true)] (rest ++ #[ret 33 (.bool false)])⟩]

/-- `%10 = io.async(c.child, .{ p, 7, io })`, a future of the type `t`, and `%12` its address. -/
def asyncI (t : TyId := tFut) (pt : TyId := tPFut) (cap : Inst := capture) (worker : String := "c.child") : Array Inst :=
  #[cap, bcall 10 t "Io.async__anon_7" #[.inst 2, .inst 9] (some worker), ⟨12, pt, .alloc⟩, store 13 12 (.inst 10)]
/-- `%k = f.await(io)` or `f.cancel(io)` of the future at `p`. -/
def awaitI (k : InstId) (t : TyId := tU32) (p : Val := .inst 12) (op : String := "await") : Inst :=
  bcall k t s!"Io.Future(u32).{op}" #[p, .inst 2]
/-- `return x`. -/
def childX : Array Inst := #[ret 99 (.inst 1)]
/-- `if (r is an error) return error.A; return x`. -/
def childErrOr (k : InstId) : Array Inst := #[⟨30, tBool, .isErr (.inst k)⟩,
  ⟨31, tNoret, .condBr (.inst 30) #[ret 32 (.errUnionErr tEU32 "A")]
    #[⟨33, tEU32, .wrapErrPayload (.inst 1)⟩, ret 34 (.inst 33)]⟩]

/-- `%k = &g` of the `threadlocal` global 0, a `u32`. -/
def navI (k : InstId) : Inst := ⟨k, tPU32, .runtimeNavPtr 0⟩

def boundChecks : List Whole := [
  -- A spawned thread has an instance of its own with the initial value, whatever this thread stored, and
  -- its store reaches no other thread's.
  { name := "bound.tls.initial", globals := #[gTls "t" tU32 (cU32 5)], want := [.val (u32 5)],
    main := #[navI 20, store 21 20 (cU32 6)] ++ spawnI ++ #[joinI 12] ++ retCell,
    child := #[navI 20, load 21 tU32 20, store 22 0 (.inst 21)] ++ childRet },
  { name := "bound.tls.own", globals := #[gTls "t" tU32 (cU32 5)], want := [.val (u32 5)],
    main := spawnI ++ #[joinI 12, navI 20, load 21 tU32 20, ret 22 (.inst 21)],
    child := #[navI 20, store 21 20 (cU32 6)] ++ childRet },
  -- The child runs its function on the captured arguments; the join waits for it.
  { name := "bound.spawn.join", main := spawnI ++ #[joinI 12] ++ retCell, child := childStore ++ childRet,
    want := [.val (u32 7)] },
  -- Before the join this thread is ahead of the child or behind it, or races with it.
  { name := "bound.spawn.order", child := childStore ++ childRet, want := [.val (u32 0), .val (u32 7)],
    main := spawnI ++ #[⟨12, tU32, .atomicLoad (.inst 0) .acquire⟩, joinI 13, ret 14 (.inst 12)] },
  { name := "bound.spawn.race", child := childStore ++ childRet, want := [.err .illegal],
    main := spawnI ++ #[load 12 tU32 0, joinI 13, ret 14 (.inst 12)] },
  -- A thread without a join or a detach at the end.
  { name := "bound.spawn.unjoined", main := spawnI ++ ok3, child := childRet, want := [.err .illegal] },
  -- The policy of the program: an assignment that can fail.
  { name := "bound.spawn.available", main := spawn1 ++ isErrOr 10 #[⟨11, tTh, .errPayload (.inst 10)⟩, joinI 12],
    child := childRet, want := [.val (.bool false)] },
  { name := "bound.spawn.fallible", main := spawn1 ++ isErrOr 10 #[⟨11, tTh, .errPayload (.inst 10)⟩, joinI 12],
    child := childRet, policy := .fallible, want := [.val (.bool false), .val (.bool true)] },
  -- No target: no worker, a function that is none of the targets, captured values of another type.
  { name := "bound.spawn.worker.none", main := spawnI (worker := none) ++ ok3, child := childRet, want := [.stuck] },
  { name := "bound.spawn.worker.other", main := spawnI (worker := some "c.other") ++ ok3, child := childRet, want := [.stuck] },
  { name := "bound.spawn.capture.type", main := spawnI (capture (cU8 7)) ++ ok3, child := childRet,
    want := [.stuck] },
  -- A stuck or panicking child has no better outcome than that.
  { name := "bound.spawn.child.panic", main := spawnI ++ #[joinI 12] ++ ok3, child := #[⟨10, tNoret, .trap⟩],
    want := [.err .panic] },
  { name := "bound.join.twice", main := spawnI ++ #[joinI 12, joinI 13] ++ ok3, child := childRet,
    want := [.err .illegal] },
  { name := "bound.detach", main := spawnI ++ #[bcall 12 tVoid "Thread.detach" #[.inst 11]] ++ ok3, child := childRet,
    want := [.val (u8 3)] },
  { name := "bound.detach.join", main := spawnI ++ #[bcall 12 tVoid "Thread.detach" #[.inst 11], joinI 13] ++ ok3,
    child := childRet, want := [.err .illegal] },
  -- A futex wait: at another value it goes on; at the value it sleeps or returns spuriously.
  { name := "bound.futexWaitU.miss", main := #[waitI 10 tVoid "Io.futexWaitUncancelable__anon_3" (cU32 5)] ++ ok3,
    want := [.val (u8 3)] },
  { name := "bound.futexWaitU.hit", main := #[waitI 10 tVoid "Io.futexWaitUncancelable__anon_3" (cU32 0)] ++ ok3,
    want := [.val (u8 3), .err .deadlock] },
  -- A value whose bits can be undetermined (a NaN's) is no futex word.
  { name := "bound.futexWaitU.float", want := [.stuck],
    main := #[waitI 10 tVoid "Io.futexWaitUncancelable__anon_3" (.float tF32 0)] ++ ok3 },
  { name := "bound.futexWait.miss", main := #[waitI 10 tEUV "Io.futexWait__anon_2" (cU32 5)] ++ retIsErr 10,
    want := [.val (.bool false)] },
  { name := "bound.futexWait.hit", main := #[waitI 10 tEUV "Io.futexWait__anon_2" (cU32 0)] ++ retIsErr 10,
    want := [.val (.bool false), .err .deadlock] },
  { name := "bound.futexWaitU.big", d := beD, want := [.val (u8 3), .err .deadlock],
    main := #[store 9 0 (cU32 1), waitI 10 tVoid "Io.futexWaitUncancelable__anon_3" (cU32 1)] ++ ok3 },
  { name := "bound.futexWait.big", d := beD, want := [.val (.bool false), .err .deadlock],
    main := #[store 9 0 (cU32 1), waitI 10 tEUV "Io.futexWait__anon_2" (cU32 1)] ++ retIsErr 10 },
  { name := "bound.futexWaitU.width", main := #[waitI 10 tVoid "Io.futexWaitUncancelable__anon_3" (cU8 0)] ++ ok3,
    want := [.stuck] },
  -- The wake ends the wait; a store alone does not.
  { name := "bound.futexWake", child := childStore ++ #[wakeI 11] ++ childRet, want := [.val (u32 7)],
    main := spawnI ++ #[waitI 12 tVoid "Io.futexWaitUncancelable__anon_3" (cU32 0), joinI 13] ++ retCell },
  { name := "bound.futexWake.none", child := childStore ++ childRet, want := [.val (u32 7), .err .deadlock],
    main := spawnI ++ #[waitI 12 tVoid "Io.futexWaitUncancelable__anon_3" (cU32 0), joinI 13] ++ retCell },
  -- `Io.Group.async`: a thread, this thread, or deferred to the await, which waits for each.
  { name := "bound.groupAsync.await", child := childStore ++ childRet, want := [.val (u32 7)],
    main := groupTask tVoid "Io.Group.async__anon_5" ++ #[groupCall 11 tEUV "Io.Group.await"] ++ retCell },
  -- Without an await: complete where this thread ran the task, a thread without a join otherwise.
  { name := "bound.groupAsync.eager", child := childStore ++ childRet, want := [.val (u32 7), .err .illegal],
    main := groupTask tVoid "Io.Group.async__anon_5" ++ retCell },
  { name := "bound.groupAsync.thread", child := childStore ++ childRet, want := [.err .illegal], env := .threaded 8,
    main := groupTask tVoid "Io.Group.async__anon_5" ++ retCell },
  { name := "bound.groupAsync.worker", child := childRet, want := [.stuck],
    main := groupTask tVoid "Io.Group.async__anon_5" "c.other" ++ ok3 },
  { name := "bound.groupConcurrent", child := childStore ++ childRet, want := [.val (u32 7)],
    main := groupTask tEUV "Io.Group.concurrent__anon_6" ++ #[groupCall 11 tEUV "Io.Group.await"] ++ retCell },
  { name := "bound.groupConcurrent.available",
    main := groupTask tEUV "Io.Group.concurrent__anon_6" ++ isErrOr 10 #[groupCall 11 tEUV "Io.Group.await"],
    child := childRet, want := [.val (.bool false)] },
  { name := "bound.groupConcurrent.fallible",
    main := groupTask tEUV "Io.Group.concurrent__anon_6" ++ isErrOr 10 #[groupCall 11 tEUV "Io.Group.await"],
    child := childRet, want := [.val (.bool false), .val (.bool true)], policy := .fallible },
  -- A task leaves its group (`Zig.ConcM.groupTask`): a write of the group's first word, which races with a plain
  -- read of it before the await.
  { name := "bound.groupConcurrent.leave", child := childRet, want := [.err .illegal],
    main := groupTask tEUV "Io.Group.concurrent__anon_6" ++ copyToken ++ #[groupCall 11 tEUV "Io.Group.await"] ++ retCell },
  { name := "bound.groupAsync.leave", child := childRet, want := [.err .illegal], env := .threaded 8,
    main := groupTask tVoid "Io.Group.async__anon_5" ++ copyToken ++ #[groupCall 11 tEUV "Io.Group.await"] ++ retCell },
  { name := "bound.groupConcurrent.copy", child := childRet, want := [.val (u32 0)],
    main := copyToken ++ groupTask tEUV "Io.Group.concurrent__anon_6" ++ #[groupCall 11 tEUV "Io.Group.await"] ++ retCell },
  -- An `Io.Group` of the function itself: `Io.Group.init` in a local, in a global, and as a value.
  { name := "bound.group.local", child := childStore ++ childRet, want := [.val (u32 7)],
    main := #[groupLocal, store 21 20 groupInitV] ++ groupAt (.inst 20) ++ retCell },
  { name := "bound.group.undefined", child := childStore ++ childRet, want := [.err .unspecified],
    main := #[groupLocal] ++ groupAt (.inst 20) ++ retCell },
  { name := "bound.group.global", child := childStore ++ childRet, want := [.val (u32 7)],
    globals := #[gNamed "g" false tGroup (some groupInitV)], main := groupAt (gptr tPGroup 0) ++ retCell },
  { name := "bound.group.copy", child := childStore ++ childRet, want := [.val (u32 7)],
    main := #[load 20 tGroup 1, store 21 1 (.inst 20)] ++ groupAt (.inst 1) ++ retCell },
  -- A group with a task is no value. No sync op is before the load, so the task has not left yet.
  { name := "bound.group.busy", child := childRet, want := [.err .unspecified],
    main := groupTask tEUV "Io.Group.concurrent__anon_6" ++ #[load 20 tGroup 1, groupCall 11 tEUV "Io.Group.await"] ++
      retCell },
  { name := "bound.groupAwait.value", main := #[groupCall 10 tEUV "Io.Group.await"] ++ retIsErr 10,
    want := [.val (.bool false)] },
  -- `cancel` requests and then joins: the child sees the request at `checkCancel` (7), or has ended
  -- before it (0: the request is a scheduling point).
  { name := "bound.groupCancel", want := [.val (u32 0), .val (u32 7)],
    child := #[bcall 10 tEUV "Io.checkCancel" #[.inst 2]] ++ childIfErr 10,
    main := groupTask tEUV "Io.Group.concurrent__anon_6" ++ #[groupCall 11 tVoid "Io.Group.cancel"] ++ retCell },
  { name := "bound.groupAwait.no.cancel", want := [.val (u32 0)],
    child := #[bcall 10 tEUV "Io.checkCancel" #[.inst 2]] ++ childIfErr 10,
    main := groupTask tEUV "Io.Group.concurrent__anon_6" ++ #[groupCall 11 tEUV "Io.Group.await"] ++ retCell },
  { name := "bound.checkCancel.main", main := #[bcall 10 tEUV "Io.checkCancel" #[.inst 2]] ++ retIsErr 10,
    want := [.val (.bool false)] },
  -- Under `--io-model translated` the futex rows are not bound: an ordinary call.
  { name := "bound.translated", io := .translated, want := [.val (u8 9)],
    main := #[waitI 10 tU8 "Io.futexWaitUncancelable__anon_3" (cU32 0), ret 11 (.inst 10)] },
  -- `Io.async`: a thread, this thread, or deferred to the await. The await gives the task's result and waits for it.
  { name := "bound.future.await", cret := tU32, child := childX, main := asyncI ++ #[awaitI 14, ret 91 (.inst 14)],
    want := [.val (u32 7)] },
  { name := "bound.future.fallible", cret := tU32, child := childX, policy := .fallible,
    main := asyncI ++ #[awaitI 14, ret 91 (.inst 14)], want := [.val (u32 7)] },
  { name := "bound.future.effect", cret := tU32, child := childStore ++ childX, main := asyncI ++ #[awaitI 14] ++ retCell,
    want := [.val (u32 7)] },
  { name := "bound.future.order", cret := tU32, child := childStore ++ childX, want := [.val (u32 0), .val (u32 7)],
    main := asyncI ++ #[⟨20, tU32, .atomicLoad (.inst 0) .acquire⟩, awaitI 14, ret 91 (.inst 20)] },
  { name := "bound.future.race", cret := tU32, child := childStore ++ childX, want := [.err .illegal], env := .threaded 8,
    main := asyncI ++ #[load 20 tU32 0, awaitI 14, ret 91 (.inst 20)] },
  -- Without an await: complete where this thread ran the task, a thread without a join otherwise.
  { name := "bound.future.unawaited", cret := tU32, child := childX, main := asyncI ++ ok3,
    want := [.val (u8 3), .err .illegal] },
  { name := "bound.future.unawaited.thread", cret := tU32, child := childX, main := asyncI ++ ok3, env := .threaded 8,
    want := [.err .illegal] },
  -- A second await, or a cancel after the await, gives the result that the first one stored in the future.
  { name := "bound.future.await.twice", cret := tU32, child := childX, want := [.val (u32 7)],
    main := asyncI ++ #[awaitI 14, awaitI 15, ret 91 (.inst 15)] },
  { name := "bound.future.await.cancel", cret := tU32, child := childX, want := [.val (u32 7)],
    main := asyncI ++ #[awaitI 14, awaitI 15 (op := "cancel"), ret 91 (.inst 15)] },
  -- `cancel` requests and then joins: the task sees the request at `checkCancel`, or has gone on before it.
  { name := "bound.future.cancel", cret := tEU32, want := [.val (.errOk (u32 7)), .val (.errErr "A")],
    child := #[bcall 10 tEUV "Io.checkCancel" #[.inst 2]] ++ childErrOr 10,
    main := asyncI tFutE tPFutE ++ #[awaitI 14 tEU32 (op := "cancel"), ret 91 (.inst 14)] },
  { name := "bound.future.await.no.cancel", cret := tEU32, want := [.val (.errOk (u32 7))],
    child := #[bcall 10 tEUV "Io.checkCancel" #[.inst 2]] ++ childErrOr 10,
    main := asyncI tFutE tPFutE ++ #[awaitI 14 tEU32, ret 91 (.inst 14)] },
  { name := "bound.future.void", cret := tVoid, child := childStore ++ #[ret 99 .void], want := [.val (u32 7)],
    main := asyncI tFutV tPFutV ++ #[awaitI 14 tVoid] ++ retCell },
  { name := "bound.future.child.panic", cret := tU32, child := #[⟨10, tNoret, .trap⟩], want := [.err .panic],
    main := asyncI ++ #[awaitI 14, ret 91 (.inst 14)] },
  -- A pending future is a value: its copy names the same task, which only one of the two can await.
  { name := "bound.future.copy", cret := tU32, child := childX, want := [.val (u32 7)],
    main := asyncI ++ #[load 20 tFut 12, ⟨21, tPFut, .alloc⟩, store 22 21 (.inst 20), awaitI 14 (p := .inst 21),
      ret 91 (.inst 14)] },
  { name := "bound.future.copy.both", cret := tU32, child := childX, want := [.err .illegal], env := .threaded 8,
    main := asyncI ++ #[load 20 tFut 12, ⟨21, tPFut, .alloc⟩, store 22 21 (.inst 20), awaitI 14 (p := .inst 21),
      awaitI 15, ret 91 (.inst 15)] },
  { name := "bound.future.part", cret := tU32, child := childX, want := [.val (u32 7)],
    main := asyncI ++ #[⟨20, tPFHold, .alloc⟩, ⟨21, tPFut, .fieldPtr (.inst 20) 0⟩, store 22 21 (.inst 10),
      awaitI 14 (p := .inst 21), ret 91 (.inst 14)] },
  { name := "bound.future.undefined", cret := tU32, child := childX, want := [.err .unspecified],
    main := #[⟨12, tPFut, .alloc⟩, awaitI 14, ret 91 (.inst 14)] },
  -- The result type that the targets give is the program's, and the child's result has its type.
  { name := "bound.future.res.none", cret := tU32, child := childX, res := none, want := [.stuck],
    main := asyncI ++ #[awaitI 14, ret 91 (.inst 14)] },
  { name := "bound.future.res.other", cret := tU32, child := childX, res := some fun r => { r with types := r.types.push .void }, want := [.stuck],
    env := .threaded 8, main := asyncI ++ #[awaitI 14, ret 91 (.inst 14)] },
  { name := "bound.future.res.ret", cret := tU32, child := childX, res := some ({ · with ret := at' 22 }), want := [.stuck],
    env := .threaded 8, main := asyncI ++ #[awaitI 14, ret 91 (.inst 14)] },
  { name := "bound.future.result.type", cret := tU32, child := childRet, want := [.stuck], env := .threaded 8,
    main := asyncI ++ #[awaitI 14, ret 91 (.inst 14)] },
  { name := "bound.future.worker.other", cret := tU32, child := childX, want := [.stuck],
    main := asyncI (worker := "c.other") ++ ok3 },
  { name := "bound.future.capture.type", cret := tU32, child := childX, want := [.stuck], env := .threaded 8,
    main := asyncI (cap := capture (cU8 7)) ++ ok3 },
  -- The await reads the result type from its pointer's type.
  { name := "bound.future.await.type", cret := tU32, child := childX, want := [.stuck],
    main := asyncI ++ #[awaitI 14 (p := .inst 0), ret 91 (.inst 14)] },
  -- A call with another number of arguments has no arm.
  { name := "bound.future.args", main := #[capture, bcall 10 tFut "Io.async__anon_7" #[.inst 2] (some "c.child")] ++ ok3,
    cret := tU32, child := childX, want := [.stuck] },
  { name := "bound.join.args", main := spawnI ++ #[bcall 12 tVoid "Thread.join" #[]] ++ ok3, child := childRet,
    want := [.stuck] }]

/-- A body over memory has no bound call; a parameter of a handle type takes its own handle only. -/
def handleChecks : List Check :=
  -- The argument, of the type `t`, stored in a block (its pointer type is the `k`th of `at'`), then `rest`.
  let handleMem (t : TyId) (k : Nat) (rest : Array Inst) := bfn "arms.f" #[t]
    (#[⟨1, at' k, .alloc⟩, ⟨2, at' k, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0)] ++ rest)
  let narrow (f : Func) := { f with
    dialect := { f.dialect with ptrBytes := 4 }, layouts := f.layouts.set! tTh { size := some 4, align := some 4 } }
  let captured : Value := .ofList [.ptr ⟨none, 8⟩, u32 7, .handle .io]
  let settled := futureVal { task := none, result := some (u32 7) }
  let pending := futureVal { task := some ⟨none, 8⟩, result := none }
  -- `Hold{ .g = .init, .x = x }` stored in a block, then `rest`.
  let hold (x : Val) (rest : Array Inst) := bfn "arms.f" #[]
    (#[⟨1, tPHold, .alloc⟩, ⟨2, tPHold, .bitcast false (.inst 1)⟩, store 3 2 (.agg tHold #[groupInitV, x])] ++ rest)
  [
  ⟨"bound.arg.io", exec (bfn "arms.f" #[tIo] ok3) [.handle .io], .val (u8 3)⟩,
  ⟨"bound.arg.io.wrong", exec (bfn "arms.f" #[tIo] ok3) [.handle (.thread 0)], .stuck⟩,
  ⟨"bound.arg.thread", exec (bfn "arms.f" #[tTh] ok3) [.handle (.thread 0)], .val (u8 3)⟩,
  ⟨"bound.arg.thread.wrong", exec (bfn "arms.f" #[tTh] ok3) [.handle .io], .stuck⟩,
  -- A handle in memory, alone and as a part, is read back as itself, and no other type reads its bytes.
  ⟨"handle.mem.thread", exec (handleMem tTh 18 #[load 4 tTh 2, ret 5 (.inst 4)]) [.handle (.thread 3)],
    .val (.handle (.thread 3))⟩,
  ⟨"handle.mem.io", exec (handleMem tIo 19 #[load 4 tIo 2, ret 5 (.inst 4)]) [.handle .io], .val (.handle .io)⟩,
  ⟨"handle.mem.part", exec (handleMem tCap 20 #[load 4 tCap 2, ret 5 (.inst 4)]) [captured], .val captured⟩,
  ⟨"handle.mem.byte", exec (handleMem tTh 18 #[⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4, ret 6 (.inst 5)])
    [.handle (.thread 3)], .err .unspecified⟩,
  ⟨"handle.mem.undefined", exec (handleMem tIo 19 #[store 4 2 (.undef tIo), load 5 tIo 2, ret 6 (.inst 5)])
    [.handle .io], .err .unspecified⟩,
  -- `Io.Group.init`: an argument, in memory, and as a constant, whose type and number of parts count.
  ⟨"bound.arg.group", exec (bfn "arms.f" #[tGroup] ok3) [.handle .ioGroup], .val (u8 3)⟩,
  ⟨"bound.arg.group.wrong", exec (bfn "arms.f" #[tGroup] ok3) [.handle .io], .stuck⟩,
  ⟨"handle.mem.group", exec (handleMem tGroup 15 #[load 4 tGroup 2, ret 5 (.inst 4)]) [.handle .ioGroup],
    .val (.handle .ioGroup)⟩,
  ⟨"handle.mem.group.byte", exec (handleMem tGroup 15 #[⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4,
    ret 6 (.inst 5)]) [.handle .ioGroup], .err .unspecified⟩,
  ⟨"handle.mem.group.w32", exec (narrow (handleMem tGroup 15 #[load 4 tGroup 2, ret 5 (.inst 4)])) [.handle .ioGroup],
    .stuck⟩,
  ⟨"const.group", exec (bfn "arms.f" #[] #[ret 1 groupInitV]) [], .val (.handle .ioGroup)⟩,
  ⟨"const.group.parts", exec (bfn "arms.f" #[] #[ret 1 (.agg tGroup #[cU8 1])]) [], .stuck⟩,
  ⟨"const.group.type", exec (bfn "arms.f" #[] #[ret 1 (.agg tU8 #[])]) [], .stuck⟩,
  ⟨"const.group.part", exec (hold (cU32 7) #[load 4 tHold 2, ret 5 (.inst 4)]) [],
    .val (.ofList [.handle .ioGroup, u32 7])⟩,
  ⟨"const.group.part.undef", exec (hold (.undef tU32) #[⟨4, tPGroup, .fieldPtr (.inst 2) 0⟩, load 5 tGroup 4,
    ret 6 (.inst 5)]) [], .val (.handle .ioGroup)⟩,
  -- An `Io.Future`: pending and settled, alone and as a part, an argument by its result type, and its bytes.
  ⟨"bound.arg.future", exec (bfn "arms.f" #[tFut] ok3) [settled], .val (u8 3)⟩,
  ⟨"bound.arg.future.result.wrong", exec (bfn "arms.f" #[tFut] ok3) [futureVal ⟨none, some (u8 7)⟩], .stuck⟩,
  ⟨"bound.arg.future.handle.wrong", exec (bfn "arms.f" #[tFut] ok3) [.handle .io], .stuck⟩,
  ⟨"bound.arg.future.task.wrong", exec (bfn "arms.f" #[tFut] ok3) [.ofList [.handle .io, .optNone]], .stuck⟩,
  ⟨"handle.mem.future", exec (handleMem tFut 28 #[load 4 tFut 2, ret 5 (.inst 4)]) [settled], .val settled⟩,
  ⟨"handle.mem.future.pending", exec (handleMem tFut 28 #[load 4 tFut 2, ret 5 (.inst 4)]) [pending], .val pending⟩,
  ⟨"handle.mem.future.err", exec (handleMem tFutE 30 #[load 4 tFutE 2, ret 5 (.inst 4)])
    [futureVal ⟨none, some (.errErr "B")⟩], .val (futureVal ⟨none, some (.errErr "B")⟩)⟩,
  ⟨"handle.mem.future.part", exec (bfn "arms.f" #[tFHold] #[⟨1, tPFHold, .alloc⟩, ⟨2, tPFHold, .bitcast false (.inst 1)⟩,
    store 3 2 (.inst 0), load 4 tFHold 2, ret 5 (.inst 4)]) [.ofList [pending, u32 7]], .val (.ofList [pending, u32 7])⟩,
  ⟨"handle.mem.future.byte", exec (handleMem tFut 28 #[⟨4, tPU8, .bitcast false (.inst 2)⟩, load 5 tU8 4,
    ret 6 (.inst 5)]) [settled], .err .unspecified⟩,
  ⟨"handle.mem.future.w32", exec (narrow (handleMem tFut 28 #[load 4 tFut 2, ret 5 (.inst 4)])) [settled], .stuck⟩,
  -- At 32-bit pointers a thread's handle has 4 bytes, and `std.Io` no encoding.
  ⟨"handle.mem.thread.w32", exec (narrow (handleMem tTh 18 #[load 4 tTh 2, ret 5 (.inst 4)])) [.handle (.thread 3)],
    .val (.handle (.thread 3))⟩,
  ⟨"handle.mem.io.w32", exec (narrow (handleMem tIo 19 #[load 4 tIo 2, ret 5 (.inst 4)])) [.handle .io], .stuck⟩,
  onBytes "bound.sequential" tPU8 .ptr (#[bcall 1 tVoid "Thread.join" #[.inst 0], ret 2 (cU8 0)]) .stuck]

/-- The value as `atomics.zig` prints it. -/
def nativeText : Value → Option String
  | .int s _ x => some (if s then toString x.toInt else toString x.toNat)
  | .bool b => some (if b then "1" else "0")
  | .optNone => some "null"
  | .optSome v => (nativeText v).map ("some " ++ ·)
  | .aggCons v .aggNil => nativeText v
  | _ => none

/-- The atomic checks that a native run on one thread shows, with their values
(test_native_atomics.py): not the ones at a big-endian target, of the order of two threads, or of a
choice that native code does not make on demand. -/
def nativeRows : List String :=
  atomicChecks.filterMap fun c =>
    if [".big", ".spurious", ".order."].any fun s => (c.name.splitOn s).length > 1 then none else
    match c.want with
    | .val v => (nativeText v).map (s!"{c.name} {·}")
    | _ => none

/-! ## The bytes of a value at every target (`encOf`)

Each check stores a value of a type at a target and compares the image with bytes written out by hand,
then reads it back. The targets: a big-endian one with 64-bit pointers (s390x, which also caps the alignment
of a wide integer at 8), x86_64, and one with 32-bit pointers (wasm32). Three more types: `u136`, `f80` as
s390x lays it out, and the 20-bit `packed struct { a: u4, b: u16 }` with a byte of padding. -/

def tgU136 : TyId := types.size + pkTypes.size + unTypes.size
def tgF80 : TyId := tgU136 + 1
def tgPad : TyId := tgU136 + 2

def tgTypes : Array Ty := #[
  .int false 136, .float 80, .struct "Pad" "packed" #[("a", pkU4), ("b", unU16)]]

def tgLayouts : Array Layout := #[
  { size := some 24, align := some 8 },
  { size := some 16, align := some 8, alignCap := some 8, floatWords := [8, 2] },
  { size := some 4, align := some 4 }]

def be64 : Dialect := { llvm .v0_17_1 with arch := "s390x", os := "linux", endian := .big }
def le64 : Dialect := { llvm .v0_17_1 with arch := "x86_64", os := "linux" }
def le32 : Dialect := { llvm .v0_17_1 with arch := "wasm32", os := "freestanding", ptrBytes := 4 }

/-- A byte as a value: a `u8`, `void` for an undefined one, an `i8` for byte `i` of a pointer, and a pair for
one with only its low `m` bits defined; `some` pair for one with the bits of a mask defined. -/
def imageByte : Zig.Byte → Value
  | .int b => .int false 8 b
  | .undef => .void
  | .ptrFrag _ i => i8 i.val
  | .part m b => two (u8 m) (.int false 8 b)
  | .mask d b => .optSome (two (.int false 8 d) (.int false 8 b))
  | _ => .optNone

/-- Integer bytes, undefined ones, and the first `n` bytes of a pointer. -/
def ints (ns : List Nat) : List Value := ns.map u8
def zeros (n : Nat) : List Value := List.replicate n (u8 0)
def undefs (n : Nat) : List Value := List.replicate n .void
def ptrBytes (n : Nat) : List Value := (List.range n).map fun (i : Nat) => i8 i

/-- The bytes of the value `v p` of the type `t` at the target `d`, for a pointer `p` to a block, and
whether they read back as that value. -/
def image (d : Dialect) (t : TyId) (v : Zig.Ptr → Value) : Zig.MemM Value := do
  let p ← Zig.allocStack 4 4
  let base := ufn #[] #[]
  let f := { base with dialect := d, types := base.types ++ tgTypes, layouts := base.layouts ++ tgLayouts }
  match itemEnc? f t with
  | some e => do
    let bs := e.encode (v p)
    let w ← StateT.lift (e.decode bs)
    pure (.ofList [.ofList (bs.toList.map imageByte), .bool (w == v p)])
  | none => StateT.lift Sem.stuck

def bytesAre (name : String) (d : Dialect) (t : TyId) (v : Zig.Ptr → Value) (bs : List Value) : Check :=
  ⟨name, image d t v, .val (.ofList [.ofList bs, .bool true])⟩

def noBytes (name : String) (d : Dialect) (t : TyId) : Check := ⟨name, image d t fun _ => .void, .stuck⟩

def slice3 (p : Zig.Ptr) : Value := .slice ⟨p, 3⟩

def targetChecks : List Check := [
  -- Scalars at big endian: the highest byte first.
  bytesAre "bytes.be.int" be64 tU32 (fun _ => u32 0x01020304) (ints [1, 2, 3, 4]),
  bytesAre "bytes.le.int" le64 tU32 (fun _ => u32 0x01020304) (ints [4, 3, 2, 1]),
  bytesAre "bytes.be.int.padded" be64 tU12 (fun _ => pkInt 12 0xABC) (ints [0x0A, 0xBC]),
  -- `u136` under s390x's alignment cap: 24 bytes, where the reference's alignment 16 makes 32.
  bytesAre "bytes.be.int.capped" be64 tgU136 (fun _ => pkInt 136 5) (zeros 23 ++ ints [5]),
  bytesAre "bytes.be.float" be64 tF64 (fun _ => dHalf3) (ints [0x3F, 0xF8] ++ zeros 6),
  bytesAre "bytes.le.float" le64 tF64 (fun _ => dHalf3) (zeros 6 ++ ints [0xF8, 0x3F]),
  -- An `f80` from 0.17: the mantissa's word, then the sign and exponent, each highest byte first.
  bytesAre "bytes.be.f80" be64 tgF80 (fun _ => fv .f80 0x3FFF8000000000000000)
    (ints [0x80] ++ zeros 7 ++ ints [0x3F, 0xFF] ++ undefs 6),
  bytesAre "bytes.be.enum" be64 unTT (fun _ => u32 7) (ints [0, 0, 0, 7]),
  -- Aggregates: the offsets are the export's, each part at the target's byte order.
  bytesAre "bytes.be.struct" be64 tP (fun _ => pair 7 9) (ints [0, 0, 0, 9, 7] ++ undefs 3),
  bytesAre "bytes.be.union" be64 unTU (fun _ => two (u32 7) (u8 9)) (ints [0, 0, 0, 7, 9] ++ undefs 3),
  bytesAre "bytes.be.errunion" be64 tEU32 (fun _ => .errOk (u32 9)) (ints [0, 0, 0, 9, 0, 0] ++ undefs 2),
  -- Packed: the first field has the lowest bits, `{ lo = 1, mid = { a = 2, b = 0x34 } }` is `0x3421`.
  bytesAre "bytes.be.packed" be64 pkO (fun _ => two (pkInt 4 1) (two (pkInt 4 2) (u8 0x34))) (ints [0x34, 0x21]),
  bytesAre "bytes.le.packed" le64 pkO (fun _ => two (pkInt 4 1) (two (pkInt 4 2) (u8 0x34))) (ints [0x21, 0x34]),
  -- `0x01342`, 20 bits in 4 bytes: at big endian the byte of padding comes first, and is zero.
  bytesAre "bytes.be.packed.padded" be64 tgPad (fun _ => two (pkInt 4 2) (pkInt 16 0x134))
    (ints [0, 0, 0x13, 0x42]),
  bytesAre "bytes.le.packed.padded" le64 tgPad (fun _ => two (pkInt 4 2) (pkInt 16 0x134))
    (ints [0x42, 0x13] ++ [two (u8 4) (u8 0)] ++ undefs 1),
  -- A vector's lane 0 is at the lowest address at both byte orders.
  bytesAre "bytes.be.vector" be64 tV4U8 (fun _ => vU8 [1, 2, 3, 4]) (ints [1, 2, 3, 4]),
  bytesAre "bytes.be.vector.wide" be64 tV4U32 (fun _ => .ofList [u32 1, u32 2, u32 3, u32 4])
    (ints [0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4]),
  -- Pointers keep their fragments; a slice's length is an integer at the target's byte order.
  bytesAre "bytes.be.pointer" be64 tPU8 .ptr (ptrBytes 8),
  bytesAre "bytes.be.slice" be64 tSlice slice3 (ptrBytes 8 ++ zeros 7 ++ ints [3]),
  bytesAre "bytes.be.slice.nullable" be64 tAzSl slice3 (ptrBytes 8 ++ zeros 7 ++ ints [3]),
  bytesAre "bytes.be.slice.nullable.zero" be64 tAzSl (fun _ => .slice ⟨.null, 3⟩) (zeros 15 ++ ints [3]),
  bytesAre "bytes.be.slice.optional" be64 tOptSl (fun p => .optSome (slice3 p)) (ptrBytes 8 ++ zeros 7 ++ ints [3]),
  bytesAre "bytes.le.slice.nullable" le64 tAzSl slice3 (ptrBytes 8 ++ ints [3] ++ zeros 7),
  -- 32-bit pointers: 4 bytes each, and a `u32` length.
  bytesAre "bytes.32.pointer" le32 tPU8 .ptr (ptrBytes 4),
  bytesAre "bytes.32.pointer.nullable" le32 tCP .ptr (ptrBytes 4),
  bytesAre "bytes.32.pointer.nullable.zero" le32 tCP (fun _ => .ptr .null) (zeros 4),
  bytesAre "bytes.32.pointer.optional" le32 tOptP (fun p => .optSome (.ptr p)) (ptrBytes 4),
  bytesAre "bytes.32.pointer.optional.null" le32 tOptP (fun _ => .optNone) (zeros 4),
  bytesAre "bytes.32.slice" le32 tSlice slice3 (ptrBytes 4 ++ ints [3, 0, 0, 0]),
  bytesAre "bytes.32.slice.nullable" le32 tAzSl slice3 (ptrBytes 4 ++ ints [3, 0, 0, 0]),
  bytesAre "bytes.32.slice.optional" le32 tOptSl (fun p => .optSome (slice3 p)) (ptrBytes 4 ++ ints [3, 0, 0, 0]),
  bytesAre "bytes.32.slice.optional.null" le32 tOptSl (fun _ => .optNone) (zeros 4 ++ undefs 4),
  -- A slice whose length is no `usize` of the target is no value there.
  ⟨"bytes.32.slice.length", do
    let p ← Zig.allocStack 4 4
    exec { roundTrip tSlice tPSlice with dialect := le32 } [.slice ⟨p, 0x100000000⟩], .stuck⟩,
  -- An index is a `u32` there; a C pointer's is signed at that width.
  ⟨"index.32.c.signed", withBytes fun p => exec { fn #[tCP] #[
    ⟨1, tU8, .ptrElemVal (.inst 0) (.int tU32 0xFFFFFFFF)⟩, ret 2 (.inst 1)] with dialect := le32 } [third p],
    .val (u8 20)⟩,
  good "index.32.array" { un tArr2 tU8 (.arrayElemVal · (.int tU32 1)) with dialect := le32 } [two (u8 3) (u8 4)]
    (u8 4),
  -- `@bitCast` of `0x3421` to `[2]u8`: the logical bits from Zig 0.17, the bytes before, which at big endian
  -- are not the bits in order.
  good "cast.be.array.logical" { pun pkO tArr2 (.bitcast false) with dialect := be64 }
    [two (pkInt 4 1) (two (pkInt 4 2) (u8 0x34))] (two (u8 0x21) (u8 0x34)),
  good "cast.le.array.memory" { pun pkO tArr2 (.bitcast false) with dialect := llvm .v0_16_0 }
    [two (pkInt 4 1) (two (pkInt 4 2) (u8 0x34))] (two (u8 0x21) (u8 0x34)),
  good "cast.be.array.memory" { pun pkO tArr2 (.bitcast false) with
      dialect := { llvm .v0_16_0 with endian := .big } } [two (pkInt 4 1) (two (pkInt 4 2) (u8 0x34))]
    (two (u8 0x34) (u8 0x21)),
  -- No dictionary: 32-bit pointers at big endian, and a pointer width without a model.
  noBytes "bytes.be32" { le32 with endian := .big } tSlice,
  noBytes "bytes.be32.struct" { le32 with endian := .big } tP,
  noBytes "bytes.16.pointer" { le32 with ptrBytes := 2 } tPU8]

/-! ## Representation casts and coercions in memory (`reprCast`, `coerces`)

The error numbering is `A = 1`, `B = 2`, `C = 3`; an error's code is a `u16`. -/

def rcTy (k : Nat) : TyId := types.size + k
def rcArrE : TyId := rcTy 0
def rcArrOpt : TyId := rcTy 1
def rcArrOptE : TyId := rcTy 2
def rcArrEU : TyId := rcTy 3
def rcU128 : TyId := rcTy 4
def rcArrABC : TyId := rcTy 5
def rcOptEU : TyId := rcTy 6
def rcOptABC : TyId := rcTy 7
def rcTup : TyId := rcTy 8
def rcPC : TyId := rcTy 9
def rcTupC : TyId := rcTy 10

/-- `[2]E`, `[2]?u8`, `[2]?E`, `[1](E!u8)`, `u128`, `[2]error{A, B, C}`, `?(E!u8)`, `?(error{A, B, C}!u8)`, the
tuples `{ *u8 }` and `{ *const u8 }`, and `*const u8`. -/
def rcTypes : Array Ty := #[
  .array 2 tSet false, .array 2 tOpt false, .array 2 tOptE false, .array 1 tEU false, .int false 128,
  .array 2 tSetABC false, .optional tEU, .optional tEUABC, .tuple #[tPU8], .ptr "one" true tU8, .tuple #[rcPC]]

def rcLayouts : Array Layout := #[
  { size := some 4, align := some 2 }, { size := some 4, align := some 1 }, { size := some 4, align := some 2 },
  { size := some 4, align := some 2 }, { size := some 16, align := some 16 }, { size := some 4, align := some 2 },
  { size := some 6, align := some 2 }, { size := some 6, align := some 2 },
  { size := some 8, align := some 8, offsets := #[0] }, ptrLayout 1, { size := some 8, align := some 8, offsets := #[0] }]

/-- `@bitCast` from `pt` to `rt` at the target `d`. -/
def rcun (pt rt : TyId) (d : Dialect := llvm .v0_15_2) : Func :=
  { numbered (un pt rt (.bitcast false)) with dialect := d, types := types ++ rcTypes, layouts := layouts ++ rcLayouts }

def rcBig : Dialect := { llvm .v0_15_2 with endian := .big }

def reprChecks : List Check := [
  -- Errors are their codes, at the target's byte order.
  good "repr.errors.to.int" (rcun rcArrE tU32) [two (.errName "A") (.errName "B")] (u32 0x00020001),
  good "repr.errors.to.int.big" (rcun rcArrE tU32 rcBig) [two (.errName "A") (.errName "B")] (u32 0x00010002),
  good "repr.errors.of.int" (rcun tU32 rcArrE) [u32 0x00020001] (two (.errName "A") (.errName "B")),
  bad "repr.errors.zero" (rcun tU32 rcArrE) [u32 0x00020000] .unspecified,
  bad "repr.errors.outside" (rcun tU32 rcArrE) [u32 0x00020003] .unspecified,
  stuckOn "repr.errors.no.table" { rcun tU32 rcArrE with errorTable := none } [u32 0x00020001],
  good "repr.opt.errors" (rcun tU32 rcArrOptE) [u32 0x00020000] (two .optNone (.optSome (.errName "B"))),
  good "repr.errunion.ok" (rcun tU32 rcArrEU) [u32 0xFF070000] (.ofList [.errOk (u8 7)]),
  good "repr.errunion.err" (rcun tU32 rcArrEU) [u32 0xFF070001] (.ofList [.errErr "A"]),
  bad "repr.errunion.padding" (rcun rcArrEU tU32) [.ofList [.errOk (u8 7)]] .unspecified,
  -- An optional: the payload, then a flag, which must be 0 or 1. A null's payload bytes are not looked at.
  good "repr.opt" (rcun tU32 rcArrOpt) [u32 0x00090105] (two (.optSome (u8 5)) .optNone),
  bad "repr.opt.flag" (rcun tU32 rcArrOpt) [u32 0x00000205] .unspecified,
  -- An `extern` struct with two bytes of padding, and an array of `auto` structs at the export's offsets.
  good "repr.extern" (rcun tU64 tS) [u64 0x0403020100000201] (.ofList [u8 1, u8 2, u32 0x04030201]),
  bad "repr.extern.padding" (rcun tS tU64) [.ofList [u8 1, u8 2, u32 3]] .unspecified,
  good "repr.auto" (rcun rcU128 tArrP) [.int false 128 (1 ||| 2 <<< 32 ||| 3 <<< 64 ||| 4 <<< 96)]
    (two (pair 2 1) (pair 4 3)),
  -- Zig 0.17 has no such cast.
  stuckOn "repr.logical" (rcun tU32 rcArrE (llvm .v0_17_1)) [u32 0x00020001],
  -- A coercion keeps the value: into a larger error set and a pointer with fewer rights, not back.
  good "coerce.array" (rcun rcArrE rcArrABC) [two (.errName "A") (.errName "B")] (two (.errName "A") (.errName "B")),
  stuckOn "coerce.array.narrow" (rcun rcArrABC rcArrE (llvm .v0_17_1)) [two (.errName "A") (.errName "B")],
  good "coerce.opt" (rcun rcOptEU rcOptABC) [.optSome (.errErr "A")] (.optSome (.errErr "A")),
  good "coerce.tuple.const" (rcun rcTup rcTupC) [.ofList [.ptr ⟨none, 8⟩]] (.ofList [.ptr ⟨none, 8⟩]),
  stuckOn "coerce.tuple.mutable" (rcun rcTupC rcTup) [.ofList [.ptr ⟨none, 8⟩]]]

/-! ## Equality of errors and optionals, and pointers to the fields of the remaining types

The types `NV = union(UTag) { a: u32, b: u8, c: noreturn }`, `X = packed struct { lo: u4, u: Nib, r: u8 }`, `T3 = packed
struct { a: u16, b: u8 }` (a host of 3 bytes in an ABI integer of 4) and `Thread` (an opaque std handle) with
their pointers, the bit-pointers `*align(1:4:2) Nib`, `*align(1:4:2) u4`, `*align(1:0:2) u4` and `*align(1:0:3) u16`, 
`*H` and `*align(1:4:2) const u4`. Their ids follow `ufn`'s. -/

def fdTy (k : Nat) : TyId := types.size + pkTypes.size + unTypes.size + k
def fdNV : TyId := fdTy 0
def fdPNV : TyId := fdTy 1
def fdX : TyId := fdTy 2
def fdPX : TyId := fdTy 3
def fdBpNib : TyId := fdTy 4
def fdBpU4 : TyId := fdTy 5
def fdBpU4At0 : TyId := fdTy 6
def fdT3 : TyId := fdTy 7
def fdPT3 : TyId := fdTy 8
def fdBpU16 : TyId := fdTy 9
def fdBpU4Const : TyId := fdTy 13
def fdThread : TyId := fdTy 10
def fdPThread : TyId := fdTy 11
def fdPH : TyId := fdTy 12
/-- `union(UTag) { a: noreturn, b: u16, c: noreturn }` of 2 bytes, as 0.16.0 lays it out, its pointer and `*u16`; the
same fields at 6 bytes, no compiler's layout, and its pointer. -/
def fdOne : TyId := fdTy 14
def fdPOne : TyId := fdTy 15
def fdPU16 : TyId := fdTy 16
def fdTwo : TyId := fdTy 17
def fdPTwo : TyId := fdTy 18

def fdTypes : Array Ty := #[
  .union "NV" "auto" (some unTag) #[("a", tU32), ("b", tU8), ("c", tNoret)], .ptr "one" false fdNV,
  .struct "X" "packed" #[("lo", pkU4), ("u", unNib), ("r", tU8)], .ptr "one" false fdX,
  .ptr "one" false unNib, .ptr "one" false pkU4, .ptr "one" false pkU4,
  .struct "T3" "packed" #[("a", unU16), ("b", tU8)], .ptr "one" false fdT3, .ptr "one" false unU16,
  .thread, .ptr "one" false fdThread, .ptr "one" false unH, .ptr "one" true pkU4,
  .union "One" "auto" (some unTag) #[("a", tNoret), ("b", unU16), ("c", tNoret)], .ptr "one" false fdOne,
  .ptr "one" false unU16, .union "Two" "auto" (some unTag) #[("a", tNoret), ("b", unU16), ("c", tNoret)],
  .ptr "one" false fdTwo]

def fdLayouts : Array Layout := #[
  { size := some 8, align := some 4 }, ptrLayout 4, { size := some 2, align := some 2 }, ptrLayout 1,
  bitPtrLayout 2 4, bitPtrLayout 2 4, bitPtrLayout 2 0, { size := some 4, align := some 4 }, ptrLayout 1,
  bitPtrLayout 3 0, { size := some 4, align := some 1, offsets := #[0, 2] }, ptrLayout 1, ptrLayout 1,
  bitPtrLayout 2 4, { size := some 2, align := some 2 }, ptrLayout 2, ptrLayout 2, { size := some 6, align := some 2 },
  ptrLayout 2]

def fdfn (params : Array TyId) (body : Array Inst) (d : Dialect := llvm .v0_17_1) : Func :=
  { ufn params body with dialect := d, types := (ufn #[] #[]).types ++ fdTypes, layouts := (ufn #[] #[]).layouts ++ fdLayouts }

/-- The argument `u : t` stored in a block (its pointer 2, of type `pt`), then `rest`. -/
def fdOn (t pt : TyId) (rest : Array Inst) (d : Dialect := llvm .v0_17_1) : Func :=
  fdfn #[t] (#[⟨1, pt, .alloc⟩, ⟨2, pt, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0)] ++ rest) d

/-- `f` on the pointer to byte `k` of the four bytes 10, 20, 30, 40. -/
def fdAt (name : String) (k : Nat) (f : Func) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => exec f [.ptr (p.elem 1 k)], want⟩

/-- The field `a` of the `T3` at the pointer argument. -/
def fdT3a (d : Dialect) : Func := fdfn #[fdPT3] #[⟨1, fdBpU16, .fieldPtr (.inst 0) 0⟩, load 2 unU16 1, ret 3 (.inst 2)] d

def fieldChecks : List Check := [
  -- An error is its name, whatever the sets; an optional is `null` or its payload.
  good "cmp.err.eq" (bin tSet tBool (.cmp .eq)) [.errName "A", .errName "A"] (.bool true),
  good "cmp.err.eq.differ" (bin tSet tBool (.cmp .eq)) [.errName "A", .errName "B"] (.bool false),
  good "cmp.err.ne" (bin tSet tBool (.cmp .ne)) [.errName "A", .errName "B"] (.bool true),
  stuckOn "cmp.err.lt" (bin tSet tBool (.cmp .lt)) [.errName "A", .errName "B"],
  good "cmp.opt.eq" (bin tOpt tBool (.cmp .eq)) [.optSome (u8 0), .optSome (u8 0)] (.bool true),
  good "cmp.opt.eq.differ" (bin tOpt tBool (.cmp .eq)) [.optSome (u8 0), .optSome (u8 1)] (.bool false),
  good "cmp.opt.null.some" (bin tOpt tBool (.cmp .eq)) [.optNone, .optSome (u8 0)] (.bool false),
  good "cmp.opt.some.null" (bin tOpt tBool (.cmp .ne)) [.optSome (u8 0), .optNone] (.bool true),
  good "cmp.opt.nulls" (bin tOpt tBool (.cmp .eq)) [.optNone, .optNone] (.bool true),
  good "cmp.opt.err" (bin tOptE tBool (.cmp .eq)) [.optSome (.errName "A"), .optSome (.errName "B")] (.bool false),
  -- A `noreturn` field takes no part in the layout (a `u8` tag after the `u32`), and its tag is no value.
  good "union.noreturn.mem" (fdOn fdNV fdPNV #[load 4 fdNV 2, ret 5 (.inst 4)]) [uv 1 (u8 9)] (uv 1 (u8 9)),
  good "union.noreturn.fieldptr" (fdOn fdNV fdPNV #[⟨4, unPU32, .fieldPtr (.inst 2) 0⟩, load 5 tU32 4, ret 6 (.inst 5)])
    [uv 0 (u32 9)] (u32 9),
  good "union.noreturn.set.tag" (fdOn fdNV fdPNV #[⟨4, tVoid, .setUnionTag (.inst 2) (.enumTag unTag 1)⟩,
    load 5 fdNV 2, ret 6 (.inst 5)]) [uv 0 (u32 5)] (uv 1 (u8 5)),
  bad "union.noreturn.tag" (fdOn fdNV fdPNV #[⟨4, unPU8, .ptrAdd false (.inst 2) (cIdx 4)⟩, store 5 4 (cU8 2),
    load 6 fdNV 2, ret 7 (.inst 6)]) [uv 1 (u8 9)] .illegal,
  -- One inhabited field that fills the union: no byte is a tag, and a decode gives that field's.
  good "union.sole.mem" (fdOn fdOne fdPOne #[load 4 fdOne 2, ret 5 (.inst 4)]) [uv 1 (pkInt 16 0x1234)]
    (uv 1 (pkInt 16 0x1234)),
  good "union.sole.payload" (fdOn fdOne fdPOne #[⟨4, unPU8, .bitcast false (.inst 2)⟩, ⟨5, unPU8, .ptrAdd false (.inst 4) (cIdx 1)⟩,
    load 6 tU8 5, ret 7 (.inst 6)]) [uv 1 (pkInt 16 0x1234)] (u8 0x12),
  good "union.sole.fieldptr" (fdOn fdOne fdPOne #[⟨4, fdPU16, .fieldPtr (.inst 2) 1⟩, load 5 unU16 4, ret 6 (.inst 5)])
    [uv 1 (pkInt 16 0x1234)] (pkInt 16 0x1234),
  good "union.sole.set.tag" (fdOn fdOne fdPOne #[⟨4, tVoid, .setUnionTag (.inst 2) (.enumTag unTag 1)⟩,
    load 5 fdOne 2, ret 6 (.inst 5)]) [uv 1 (pkInt 16 0x1234)] (uv 1 (pkInt 16 0x1234)),
  stuckOn "union.sole.set.tag.never" (fdOn fdOne fdPOne #[⟨4, tVoid, .setUnionTag (.inst 2) (.enumTag unTag 0)⟩,
    ret 5 (cU8 0)]) [uv 1 (pkInt 16 0x1234)],
  -- Of another size than its field's, or with two inhabited fields (`union.mem.layout`), the layout is not known.
  stuckOn "union.sole.size" (fdOn fdTwo fdPTwo #[load 4 fdTwo 2, ret 5 (.inst 4)]) [uv 1 (pkInt 16 0x1234)],
  stuckOn "union.sole.size.fieldptr" (fdfn #[fdPTwo] #[⟨1, fdPU16, .fieldPtr (.inst 0) 1⟩, ret 2 (cU8 0)]) [.ptr Zig.Ptr.null],
  stuckOn "union.sole.size.set.tag" (fdfn #[fdPTwo] #[⟨1, tVoid, .setUnionTag (.inst 0) (.enumTag unTag 1)⟩,
    ret 2 (cU8 0)]) [.ptr Zig.Ptr.null],
  -- A tuple's field, and a field of a std handle, at the exporter's offset.
  good "fieldptr.tuple" (fdOn tTup tPTup #[⟨4, tPBool, .fieldPtr (.inst 2) 1⟩, load 5 tBool 4, ret 6 (.inst 5)])
    [two (u8 7) (.bool true)] (.bool true),
  fdAt "fieldptr.handle" 0 (fdfn #[fdPThread] #[⟨1, tPU8, .fieldPtr (.inst 0) 1⟩, load 2 tU8 1, ret 3 (.inst 2)])
    (.val (u8 30)),
  stuckOn "fieldptr.tuple.past" (fdOn tTup tPTup #[⟨4, tPBool, .fieldPtr (.inst 2) 5⟩, ret 5 (cU8 0)])
    [two (u8 7) (.bool true)],
  -- The parent of a field of a tuple, a tagged union and an `extern` union; none of a packed struct.
  good "parent.tuple" (fdOn tTup tPTup #[⟨4, tPBool, .fieldPtr (.inst 2) 1⟩, ⟨5, tPTup, .fieldParentPtr (.inst 4) 1⟩,
    load 6 tTup 5, ret 7 (.inst 6)]) [two (u8 7) (.bool true)] (two (u8 7) (.bool true)),
  good "parent.union" (fdOn unTU unPTU #[⟨4, unPU8, .fieldPtr (.inst 2) 1⟩, ⟨5, unPTU, .fieldParentPtr (.inst 4) 1⟩,
    load 6 unTU 5, ret 7 (.inst 6)]) [.ofList [u32 7, u8 3]] (.ofList [u32 7, u8 3]),
  fdAt "parent.union.outside" 0 (fdfn #[unPU32] #[⟨1, unPU, .fieldParentPtr (.inst 0) 0⟩, ret 2 (cU8 0)]) (.err .illegal),
  fdAt "parent.extern.union" 1 (fdfn #[unPU8] #[⟨1, unPE, .fieldParentPtr (.inst 0) 1⟩, ⟨2, unPU8, .fieldPtr (.inst 1) 1⟩,
    load 3 tU8 2, ret 4 (.inst 3)]) (.val (u8 20)),
  fdAt "parent.packed.struct" 1 (fdfn #[tPU8] #[⟨1, pkPW, .fieldParentPtr (.inst 0) 2⟩, ret 2 (cU8 0)]) .stuck,
  -- A field of a packed union inside a packed struct has the union's bit-pointer: 20 = 0x14.
  fdAt "packed.bitptr.union" 1 (fdfn #[fdPX] #[⟨1, fdBpNib, .fieldPtr (.inst 0) 1⟩, ⟨2, fdBpU4, .fieldPtr (.inst 1) 0⟩,
    load 3 pkU4 2, ret 4 (.inst 3)]) (.val (pkInt 4 1)),
  fdAt "packed.bitptr.union.offset" 1 (fdfn #[fdPX] #[⟨1, fdBpNib, .fieldPtr (.inst 0) 1⟩,
    ⟨2, fdBpU4At0, .fieldPtr (.inst 1) 0⟩, load 3 pkU4 2, ret 4 (.inst 3)]) .stuck,
  -- A cast to a bit-pointer with fewer rights is the same pointer; one to other bits is no coercion.
  fdAt "packed.bitptr.cast" 1 (fdfn #[fdPX] #[⟨1, fdBpNib, .fieldPtr (.inst 0) 1⟩, ⟨2, fdBpU4, .fieldPtr (.inst 1) 0⟩,
    ⟨3, fdBpU4Const, .bitcast false (.inst 2)⟩, load 4 pkU4 3, ret 5 (.inst 4)]) (.val (pkInt 4 1)),
  fdAt "packed.bitptr.cast.offset" 1 (fdfn #[fdPX] #[⟨1, fdBpU4At0, .fieldPtr (.inst 0) 0⟩,
    ⟨2, fdBpU4Const, .bitcast false (.inst 1)⟩, load 3 pkU4 2, ret 4 (.inst 3)]) .stuck,
  -- Big endian: the host's bytes are in the other order (10, 20, 30 is `0x0a141e`).
  fdAt "packed.bitptr.big.order" 0 (fdT3a { llvm .v0_15_2 with endian := .big }) (.val (.int false 16 0x141e)),
  fdAt "packed.bitptr.little.order" 0 (fdT3a (llvm .v0_15_2)) (.val (.int false 16 0x140a)),
  -- Zig 0.17 reads the host's 4-byte ABI integer, whose padding must be 0.
  fdAt "packed.bitptr.big.padding" 0 (fdT3a bigEndian) (.err .unspecified),
  good "packed.bitptr.big.cell" (fdOn fdT3 fdPT3 #[⟨4, fdBpU16, .fieldPtr (.inst 2) 0⟩, store 5 4 (.int unU16 0x1234),
    load 6 fdT3 2, ret 7 (.inst 6)] bigEndian) [two (.int false 16 7) (u8 9)] (two (.int false 16 0x1234) (u8 9)),
  bad "packed.bitptr.big.undef" (fdOn fdT3 fdPT3 #[⟨4, fdBpU16, .fieldPtr (.inst 2) 0⟩, store 5 4 (.undef unU16),
    load 6 unU16 4, ret 7 (.inst 6)] bigEndian) [two (.int false 16 7) (u8 9)] .unspecified,
  -- A field narrower than its packed union is not in the union's first byte at big endian.
  fdAt "union.packed.fieldptr.narrow" 0 (fdfn #[fdPH] #[⟨1, unPU8, .fieldPtr (.inst 0) 1⟩, load 2 tU8 1, ret 3 (.inst 2)])
    (.val (u8 10)),
  fdAt "union.packed.fieldptr.narrow.bigendian" 0 (fdfn #[fdPH] #[⟨1, unPU8, .fieldPtr (.inst 0) 1⟩, load 2 tU8 1,
    ret 3 (.inst 2)] bigEndian) .stuck]

/-- The bytes of the constant `v` in a global of the type `t` at the target `d` (`constBytes`). -/
def constAre (name : String) (d : Dialect) (t : TyId) (v : Val) (bs : List Value) : Check :=
  ⟨name, constImage d t v, .val (.ofList bs)⟩
where
  constImage (d : Dialect) (t : TyId) (v : Val) : Zig.MemM Value :=
    let base := ufn #[] #[]
    let f := { base with dialect := d, types := base.types ++ tgTypes, layouts := base.layouts ++ tgLayouts }
    match constBytes f some true t v with
    | some bs => pure (.ofList (bs.toList.map imageByte))
    | none => StateT.lift Sem.stuck

def constNone (name : String) (d : Dialect) (t : TyId) (v : Val) : Check :=
  ⟨name, constAre.constImage d t v, .stuck⟩

/-- Constants with parts that no value of `encOf` has (`undefined`, a NaN's exact bits) at the other targets. -/
def targetInitChecks : List Check :=
  let s := .agg tS #[cU8 1, .undef tU8, .int tU32 0x01020304]
  let o := .agg pkO #[.undef pkU4, .agg pkI #[.int pkU4 5, cU8 7]]
  let w := .agg tV4U7 #[.int tU7 1, .undef tU7, .int tU7 3, .int tU7 4]
  [constAre "init.be.struct" be64 tS s (ints [1] ++ undefs 3 ++ ints [1, 2, 3, 4]),
    constAre "init.be.nan" be64 tF32 (.float tF32 0x7fc00001) (ints [0x7f, 0xc0, 0, 1]),
    constAre "init.be.f80" be64 tgF80 (.float tgF80 0x3FFF8000000000000000)
      (ints [0x80] ++ zeros 7 ++ ints [0x3F, 0xFF] ++ undefs 6),
    -- A NaN's exact bits in the same words (`Zig.wordsEncOf`).
    constAre "init.be.f80.nan" be64 tgF80 (.float tgF80 0x7FFFC000000000000001)
      (ints [0xC0] ++ zeros 6 ++ ints [1, 0x7F, 0xFF] ++ undefs 6),
    -- Lane 0 is the highest: `1 << 21 | undefined << 14 | 3 << 7 | 4`, 28 bits in 4 bytes, the highest byte first.
    constAre "init.be.vec.bits" be64 tV4U7 w
      [two (u8 4) (u8 0), .optSome (two (u8 0xE0) (u8 0x20)), two (u8 6) (u8 1), u8 0x84],
    -- `undefined` in a packed constant: its bits up to Zig 0.16; none where the type is stored extended.
    constAre "init.be.packed.undef" { llvm .v0_16_0 with arch := "s390x", endian := .big } pkO o
      [u8 7, .optSome (two (u8 0xF0) (u8 0x50))],
    constNone "init.be.packed.undef.extended" be64 pkO o,
    constAre "init.be.slice.undef" be64 tSlice (.sliceConst tSlice (.undef tMany) (cIdx 3))
      (undefs 8 ++ zeros 7 ++ ints [3]),
    constAre "init.32.slice.undef" le32 tSlice (.sliceConst tSlice (.undef tMany) (cIdx 3))
      (undefs 4 ++ ints [3, 0, 0, 0]),
    constAre "init.32.slice.undef.length" le32 tSlice (.sliceConst tSlice (gptr tMany 0) (.undef tU64))
      (ptrBytes 4 ++ undefs 4),
    constNone "init.32.slice.length" le32 tSlice (.sliceConst tSlice (.undef tMany) (cIdx 0x100000000)),
    constAre "init.32.ptr" le32 tPU8 (gptr tPU8 0 1) (ptrBytes 4)]

/-! ## A NaN constant in memory

A store of a NaN constant writes its exact bits, alone and as an array item or a field; so does a `@memset` to
the constant alone. A NaN that is a value, and one in another constant, has undefined bits. -/

/-- A float format of `w` bits: the bits of a NaN with a payload, its size and alignment at a target, and its
bytes there without padding, written out by hand. -/
structure NanFmt where
  dl : Dialect
  w : Nat
  bits : Nat
  layout : Layout
  bytes : List Nat

namespace NanFmt

def size (n : NanFmt) : Nat := n.layout.size.getD 0
def align (n : NanFmt) : Nat := n.layout.align.getD 1

/-- The float type; `struct { n: fN, b: u8 }`, `[2]fN`, `?fN`, `[2]` of the struct, and `@Vector(2, fN)` with
its lanes at their stride; then a pointer to each, and one to lane 1 of the vector. -/
def tF : TyId := types.size
def tSt : TyId := types.size + 1
def tAr : TyId := types.size + 2
def tOp : TyId := types.size + 3
def tSa : TyId := types.size + 4
def tVe : TyId := types.size + 5
def ptr (t : TyId) : TyId := t + 6
def tLane : TyId := types.size + 12

/-- `body` on a pointer to a block of the type `t` whose bytes are all `0xAA`, and on the NaN as a value; then
the block's bytes. -/
def after (n : NanFmt) (t : TyId) (size : Nat) (op : Op) (pt : TyId := ptr t) : Zig.MemM Value := do
  let (s, a) := (n.size, n.align)
  let p ← Zig.allocStack size 16
  Zig.storeBytes p 16 (Array.replicate size (.int 0xAA))
  let tys := #[.float n.w, .struct "NS" "auto" #[("n", tF), ("b", tU8)], .array 2 tF false, .optional tF,
    .array 2 tSt false, .vector 2 tF]
  let lays : Array Layout := #[n.layout, { size := some (s + a), align := some a, offsets := #[0, s] },
    { size := some (2 * s), align := some a }, { size := some (s + a), align := some a },
    { size := some (2 * (s + a)), align := some a },
    { size := some (2 * s), align := some a, stridedLanes := true }]
  let f := fn #[pt, tF] #[⟨2, tVoid, op⟩, ret 3 (cU8 0)]
  let _ ← exec { f with
    dialect := n.dl
    types := types ++ tys ++ (Array.range 6).map (fun k => .ptr "one" false (tF + k)) ++ #[.ptr "one" false tF]
    layouts := layouts ++ lays ++ Array.replicate 6 (ptrLayout a) ++
      #[{ ptrLayout a with vectorIndex := some 1, stridedLanes := true }] }
    [.ptr p, match floatFmt? n.w with | some fmt => fv fmt n.bits | none => .void]
  pure (.ofList ((← Zig.loadBytes p size 16).toList.map imageByte))

def checks (name : String) (n : NanFmt) : List Check :=
  let nan := .float tF n.bits
  let (s, a) := (n.size, n.align)
  let (exact, kept) := (ints n.bytes ++ undefs (s - n.bytes.length), ints (List.replicate s 0xAA))
  let check (what : String) (got : Zig.MemM Value) (want : List Value) : Check :=
    ⟨"nan." ++ what ++ "." ++ name, got, .val (.ofList want)⟩
  let st := .agg tSt #[nan, cU8 7]
  let rest := ints [7] ++ undefs (a - 1)
  let store (v : Val) : Op := .store (.inst 0) v
  [ check "store" (n.after tF s (store nan)) exact,
    check "store.struct" (n.after tSt (s + a) (store st)) (exact ++ rest),
    check "store.array" (n.after tAr (2 * s) (store (.agg tAr #[nan, nan]))) (exact ++ exact),
    check "store.nested" (n.after tSa (2 * (s + a)) (store (.agg tSa #[st, st])))
      (exact ++ rest ++ exact ++ rest),
    check "store.lane" (n.after tVe (2 * s) (store nan) tLane) (kept ++ exact),
    check "memset" (n.after tAr (2 * s) (.memset (.inst 0) nan)) (exact ++ exact),
    -- The NaN as a value.
    check "value.store" (n.after tF s (store (.inst 1))) (undefs s),
    check "value.memset" (n.after tAr (2 * s) (.memset (.inst 0) (.inst 1))) (undefs (2 * s)),
    -- In another constant, and where the generated code stores the value.
    check "opt" (n.after tOp (s + a) (store (.optSome tOp nan))) (undefs s ++ ints [1] ++ undefs (a - 1)),
    check "memset.struct" (n.after tSa (2 * (s + a)) (.memset (.inst 0) st)) (undefs s ++ rest ++ undefs s ++ rest),
    check "lane.runtime" (n.after tVe (2 * s) (.vectorStoreElem (.inst 0) (cIdx 1) nan)) (kept ++ undefs s) ]

end NanFmt

def nanChecks : List Check :=
  let lay (size align : Nat) : Layout := { size := some size, align := some align }
  let both (name : String) (w bits : Nat) (be : List Nat) (l lbe : Layout) :=
    NanFmt.checks ("le." ++ name) ⟨le64, w, bits, l, be.reverse⟩ ++ NanFmt.checks ("be." ++ name) ⟨be64, w, bits, lbe, be⟩
  both "f16" 16 0x7E01 [0x7E, 1] (lay 2 2) (lay 2 2) ++
  both "f32" 32 0x7FC00102 [0x7F, 0xC0, 1, 2] (lay 4 4) (lay 4 4) ++
  both "f64" 64 0x7FF8000001020304 [0x7F, 0xF8, 0, 0, 1, 2, 3, 4] (lay 8 8) (lay 8 8) ++
  both "f128" 128 0x7FFF8000000000000000000001020304 ([0x7F, 0xFF, 0x80] ++ List.replicate 9 0 ++ [1, 2, 3, 4])
    (lay 16 16) { lay 16 8 with alignCap := some 8 } ++
  -- At big endian the mantissa's word, then the sign and exponent (`tgLayouts`).
  NanFmt.checks "le.f80" ⟨le64, 80, 0x7FFFC000000000010203, lay 16 16, [3, 2, 1, 0, 0, 0, 0, 0xC0, 0xFF, 0x7F]⟩ ++
  NanFmt.checks "be.f80" ⟨be64, 80, 0x7FFFC000000000010203, { lay 16 8 with alignCap := some 8, floatWords := [8, 2] },
    [0xC0, 0, 0, 0, 0, 1, 2, 3, 0x7F, 0xFF]⟩

/-! ## Values carried as bytes

`cr t` is "a `t` carried as bytes" (`carriedId`) in the table of `crFn`: that of `ufn`, `FP { v: f32, n: u8 }`,
`*FP` and `?FP`. A carried value is its bytes, written out here (`mix`). -/

def crFP : TyId := un0 30
def crPFP : TyId := un0 31
def crOFP : TyId := un0 32

def crFn (params : Array TyId) (body : Array Inst) : Func :=
  let f := ufn params body
  { f with types := f.types ++ #[.struct "FP" "extern" #[("v", tF32), ("n", tU8)], .ptr "one" false crFP, .optional crFP]
           layouts := f.layouts ++ #[{ size := some 8, align := some 4, offsets := #[0, 4] }, ptrLayout 4,
             { size := some 12, align := some 4 }] }

def cr (t : TyId) : TyId := carriedId (crFn #[] #[]) t

/-- `n` undefined bytes. -/
def und (n : Nat) : Value := .bytes (Array.replicate n .undef)
/-- The bytes `ns`, an undefined one for each `none`. -/
def mix (ns : List (Option Nat)) : Value :=
  .bytes (ns.map fun | some n => Zig.Byte.int (BitVec.ofNat 8 n) | none => .undef).toArray
/-- The bytes of `P { x: 3, y: undefined }`: `y` is at 0 and `x` at 4. -/
def pBytes : List (Option Nat) := [none, none, none, none, some 3, none, none, none]
/-- The bytes of the payload `n` in an `E!u8`: the code, the payload and a byte of padding. -/
def euBytes (n : Option Nat) : Value := mix [some 0, some 0, n, none]
/-- The bytes of the error `e` in an `E!u8`. -/
def euErr (e : String) : Value := .bytes (#[.errFrag e 0, .errFrag e 1, .undef, .undef])

/-- One instruction of the type `rt` on one argument carried as a `t`. -/
def crUn (t rt : TyId) (op : Val → Op) : Func := crFn #[cr t] #[⟨1, rt, op (.inst 0)⟩, ret 2 (.inst 1)]
/-- One instruction of the type `rt` without arguments. -/
def crMk (rt : TyId) (op : Op) : Func := crFn #[] #[⟨0, rt, op⟩, ret 1 (.inst 0)]
/-- The carried argument in a stack block of the pointer type `pt` (the pointer 2), then `rest`. -/
def crMem (t pt : TyId) (rest : Array Inst) : Func :=
  crFn #[cr t] (#[⟨1, pt, .alloc⟩, ⟨2, pt, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0)] ++ rest)

/-- `f` on `withBytes`'s bytes, of which the second is made undefined first. -/
def onHole (name : String) (pt : TyId) (body : Array Inst) (want : Outcome) : Check :=
  ⟨name, withBytes fun p => do
    Zig.storeBytes (p.elem 1 1) 1 #[.undef]
    exec (crFn #[pt] body) [.ptr p], want⟩

def carriedChecks : List Check := [
  -- An argument that no path reads (`Zig.undefArg`), and one of the type itself.
  good "carried.arg.unread" (crFn #[cr tU32] #[ret 1 (cU8 7)]) [und 4] (u8 7),
  stuckOn "carried.arg.plain" (crFn #[tU32] #[ret 1 (cU8 7)]) [und 4],
  -- A value of the type is not its bytes.
  stuckOn "carried.arg.value" (crFn #[cr tU32] #[ret 1 (cU8 7)]) [u32 3],
  stuckOn "carried.arg.past" (crFn #[cr (cr tU8)] #[ret 1 (cU8 7)]) [und 1],
  -- The fields of `P { x: u8, y: u32 }`, `y` first in memory.
  good "carried.field" (crUn tP tU8 (.structFieldVal · 0)) [mix pBytes] (u8 3),
  bad "carried.field.undef" (crUn tP tU32 (.structFieldVal · 1)) [mix pBytes] .unspecified,
  good "carried.field.kept" (crUn tP (cr tU32) (.structFieldVal · 1)) [mix pBytes] (und 4),
  good "carried.field.kept.offset" (crUn tP (cr tU8) (.structFieldVal · 0)) [mix pBytes] (mix [some 3]),
  good "carried.field.bytes" (crUn tP tU32 (.structFieldVal · 1))
    [mix [some 1, some 2, some 3, some 4, none, none, none, none]] (u32 0x04030201),
  bad "carried.field.bytes.undef" (crUn tP tU8 (.structFieldVal · 0))
    [mix [some 1, some 2, some 3, some 4, none, none, none, none]] .unspecified,
  -- A part of a part: one undefined byte of `N.p` leaves `N.on` alone.
  good "carried.field.nested" (crUn tN tBool (.structFieldVal · 1))
    [mix (pBytes ++ [some 1, none, none, none])] (.bool true),
  bad "carried.field.nested.undef" (crUn tN tP (.structFieldVal · 0))
    [mix (pBytes ++ [some 1, none, none, none])] .unspecified,
  good "carried.item" (crUn tArr tU8 (.arrayElemVal · (cIdx 2))) [mix [some 1, none, some 3, some 4]] (u8 3),
  bad "carried.item.undef" (crUn tArr tU8 (.arrayElemVal · (cIdx 1))) [mix [some 1, none, some 3, some 4]]
    .unspecified,
  bad "carried.item.past" (crUn tArr tU8 (.arrayElemVal · (cIdx 4))) [mix [some 1, none, some 3, some 4]] .illegal,
  -- `?u8`: the payload, then the flag.
  good "carried.null.test" (crUn tOpt tBool .isNull) [mix [none, some 1]] (.bool false),
  good "carried.null.test.null" (crUn tOpt tBool .isNull) [mix [none, some 0]] (.bool true),
  good "carried.nonnull.test" (crUn tOpt tBool .isNonNull) [mix [none, some 1]] (.bool true),
  bad "carried.null.undef" (crUn tOpt tBool .isNull) [und 2] .unspecified,
  bad "carried.nonnull.undef" (crUn tOpt tBool .isNonNull) [und 2] .unspecified,
  good "carried.payload" (crUn tOpt tU8 .optPayload) [mix [some 5, some 1]] (u8 5),
  bad "carried.payload.undef" (crUn tOpt tU8 .optPayload) [mix [none, some 1]] .unspecified,
  good "carried.payload.kept" (crUn tOpt (cr tU8) .optPayload) [mix [none, some 1]] (und 1),
  -- `E!u8`.
  good "carried.err.test" (crUn tEU tBool .isErr) [euBytes none] (.bool false),
  good "carried.err.test.err" (crUn tEU tBool .isErr) [euErr "B"] (.bool true),
  bad "carried.err.test.foreign" (crUn tEU tBool .isErr) [euErr "C"] .unspecified,
  good "carried.nonerr.test" (crUn tEU tBool .isNonErr) [euBytes none] (.bool true),
  bad "carried.err.undef" (crUn tEU tBool .isErr) [und 4] .unspecified,
  bad "carried.nonerr.undef" (crUn tEU tBool .isNonErr) [und 4] .unspecified,
  good "carried.err.payload" (crUn tEU tU8 .errPayload) [euBytes (some 5)] (u8 5),
  bad "carried.err.payload.undef" (crUn tEU tU8 .errPayload) [euBytes none] .unspecified,
  good "carried.err.payload.kept" (crUn tEU (cr tU8) .errPayload) [euBytes none] (und 1),
  good "carried.err.code" (crUn tEU tSet .errCode) [euErr "B"] (.errName "B"),
  bad "carried.err.code.undef" (crUn tEU tSet .errCode) [und 4] .unspecified,
  -- `U`: the payload, the tag at 4.
  good "carried.tag" (crUn unU unTag .unionTag) [mix [none, none, none, none, some 1, none, none, none]] (u8 1),
  bad "carried.tag.undef" (crUn unU unTag .unionTag) [und 8] .unspecified,
  good "carried.union.field" (crUn unU tU32 (.structFieldVal · 0))
    [mix [some 7, some 0, some 0, some 0, some 0, none, none, none]] (u32 7),
  bad "carried.union.field.undef" (crUn unU tU32 (.structFieldVal · 0))
    [mix [none, none, none, none, some 0, none, none, none]] .unspecified,
  good "carried.union.field.kept" (crUn unU (cr tU32) (.structFieldVal · 0))
    [mix [none, none, none, none, some 0, none, none, none]] (und 4),
  bad "carried.union.field.inactive" (crUn unU tU8 (.structFieldVal · 1))
    [mix [none, none, none, none, some 0, none, none, none]] .illegal,
  good "carried.extern.field" (crUn unE tU8 (.structFieldVal · 1)) [mix [some 7, none, none, none]] (u8 7),
  bad "carried.extern.field.undef" (crUn unE tU32 (.structFieldVal · 0)) [mix [some 7, none, none, none]]
    .unspecified,
  good "carried.extern.field.kept" (crUn unE (cr tU8) (.structFieldVal · 1)) [mix [some 7, none, none, none]]
    (mix [some 7]),
  -- An instruction that makes a carried value keeps `undefined` as undefined bytes.
  good "carried.make.some" (crMk (cr tOpt) (.wrapOptional (.undef tU8))) [] (mix [none, some 1]),
  good "carried.make.some.value" (crMk (cr tOpt) (.wrapOptional (cU8 5))) [] (mix [some 5, some 1]),
  stuckOn "carried.make.some.type" (crMk (cr tEU) (.wrapOptional (.undef tU8))) [],
  stuckOn "carried.make.some.part" (crMk (cr tOpt) (.wrapOptional (.int tU32 5))) [],
  -- An optional pointer has its payload's bytes.
  good "carried.make.some.ptr" (crMk (cr tOptP) (.wrapOptional (.undef tPU8))) [] (und 8),
  good "carried.make.ok" (crMk (cr tEU) (.wrapErrPayload (.undef tU8))) [] (euBytes none),
  good "carried.make.ok.value" (crMk (cr tEU) (.wrapErrPayload (cU8 5))) [] (euBytes (some 5)),
  stuckOn "carried.make.ok.part" (crMk (cr tEU) (.wrapErrPayload (.int tU32 5))) [],
  stuckOn "carried.make.ok.type" (crMk (cr tOpt) (.wrapErrPayload (.undef tU8))) [],
  good "carried.make.union" (crMk (cr unU) (.unionInit 1 (.undef tU8))) []
    (mix [none, none, none, none, some 1, none, none, none]),
  good "carried.make.extern" (crMk (cr unE) (.unionInit 1 (.undef tU8))) [] (und 4),
  good "carried.make.extern.value" (crMk (cr unE) (.unionInit 1 (cU8 7))) [] (mix [some 7, none, none, none]),
  -- No byte of a union is a pointer's, unless the field is a value.
  stuckOn "carried.make.extern.ptr" (crFn #[cr tPU8] #[⟨1, cr unPUn, .unionInit 0 (.inst 0)⟩, ret 2 (cU8 0)])
    [.bytes ((Array.range 8).map fun i => .ptrFrag Zig.Ptr.null (Fin.ofNat 8 i))],
  good "carried.make.extern.ptr.value" (crFn #[tPU8] #[⟨1, cr unPUn, .unionInit 0 (.inst 0)⟩, ret 2 (cU8 0)])
    [.ptr Zig.Ptr.null] (u8 0),
  coverage "carried.make.extern.ptr.outside" (crMk (cr unPUn) (.unionInit 0 (.inst 9))) 0 true (cr tPU8),
  coverage "carried.make.extern.ptr.inside" (crMk (cr unPUn) (.unionInit 0 (.inst 9))) 0 false tPU8,
  good "carried.make.struct" (crMk (cr tP) (.aggregateInit #[cU8 3, .undef tU32])) [] (mix pBytes),
  stuckOn "carried.make.struct.count" (crMk (cr tP) (.aggregateInit #[cU8 3])) [],
  stuckOn "carried.make.struct.part" (crMk (cr tP) (.aggregateInit #[.int tU32 3, .undef tU32])) [],
  -- The constant's sentinel is an item of the value.
  good "carried.make.sentinel" (crMk (cr tArrZv) (.aggregateInit #[cU8 3, .undef tU8])) []
    (mix [some 3, none, some 5]),
  -- A sentinel without a value makes no array: its bytes would all be undefined.
  stuckOn "carried.make.sentinel.unknown" (crMk (cr tArrZ) (.aggregateInit #[cU8 3, .undef tU8])) [],
  coverage "carried.make.sentinel.unknown.outside" (crMk (cr tArrZ) (.aggregateInit #[cU8 3, .undef tU8])) 0 true,
  coverage "carried.make.sentinel.inside" (crMk (cr tArrZv) (.aggregateInit #[cU8 3, .undef tU8])) 0 false,
  stuckOn "carried.make.plain" (crMk tP (.aggregateInit #[cU8 3, .undef tU32])) [],
  -- A NaN constant is its bits, where a value of the model has one NaN.
  good "carried.make.nan" (crMk (cr crFP) (.aggregateInit #[.float tF32 0x7fc00001, .undef tU8])) []
    (mix [some 1, some 0, some 0xc0, some 0x7f, none, none, none, none]),
  -- Memory: a load copies part by part, a store writes the bytes.
  onHole "carried.load" tPArr #[load 1 (cr tArr) 0, ⟨2, tU8, .arrayElemVal (.inst 1) (cIdx 2)⟩, ret 3 (.inst 2)]
    (.val (u8 30)),
  onHole "carried.load.undef" tPArr #[load 1 (cr tArr) 0, ⟨2, tU8, .arrayElemVal (.inst 1) (cIdx 1)⟩,
    ret 3 (.inst 2)] (.err .unspecified),
  onHole "carried.load.value" tPArr #[load 1 (cr tArr) 0, ret 2 (.inst 1)]
    (.val (mix [some 10, none, some 30, some 40])),
  onHole "carried.load.plain" tPArr #[load 1 tArr 0, ret 2 (cU8 0)] (.err .unspecified),
  ⟨"carried.load.outside", withBytes fun p => exec (crFn #[tPArr] #[load 1 (cr tArr) 0, ret 2 (cU8 0)])
    [.ptr (p.elem 1 1)], .err .illegal⟩,
  -- An undefined flag makes the whole optional undefined, and no error.
  good "carried.load.flag" (crMem tOpt tPOpt #[load 4 (cr tOpt) 2, ret 5 (.inst 4)]) [mix [some 5, none]] (und 2),
  good "carried.store.parts" (crMem tP tPP #[load 4 (cr tP) 2, ret 5 (.inst 4)]) [mix pBytes] (mix pBytes),
  -- Bytes that belong to no part are undefined in the copy: padding, the payload of `null`, of an error and of
  -- another variant.
  good "carried.load.padding" (crMem tP tPP #[load 4 (cr tP) 2, ret 5 (.inst 4)]) [mix ((List.range 8).map some)]
    (mix [some 0, some 1, some 2, some 3, some 4, none, none, none]),
  good "carried.load.null" (crMem tOpt tPOpt #[load 4 (cr tOpt) 2, ret 5 (.inst 4)]) [mix [some 5, some 0]]
    (mix [none, some 0]),
  good "carried.load.some" (crMem tOpt tPOpt #[load 4 (cr tOpt) 2, ret 5 (.inst 4)]) [mix [none, some 1]]
    (mix [none, some 1]),
  good "carried.load.ok" (crMem tEU tPEU #[load 4 (cr tEU) 2, ret 5 (.inst 4)]) [euBytes none] (euBytes none),
  good "carried.load.err" (crMem tEU tPEU #[load 4 (cr tEU) 2, ret 5 (.inst 4)])
    [.bytes #[.errFrag "B" 0, .errFrag "B" 1, .int 7, .int 7]] (euErr "B"),
  good "carried.load.variant" (crMem unU unPU #[load 4 (cr unU) 2, ret 5 (.inst 4)])
    [mix [some 1, some 2, some 3, some 4, some 1, none, none, none]]
    (mix [some 1, none, none, none, some 1, none, none, none]),
  good "carried.load.tag" (crMem unU unPU #[load 4 (cr unU) 2, ret 5 (.inst 4)])
    [mix [some 1, some 2, some 3, some 4, none, none, none, none]] (und 8),
  -- `y` is at 0 and `x` at 4.
  good "carried.store.offset" (crMem tP tPP #[⟨4, tPU8, .fieldPtr (.inst 2) 0⟩, load 5 tU8 4, ret 6 (.inst 5)])
    [mix pBytes] (u8 3),
  bad "carried.store.undef" (crMem tP tPP #[⟨4, tPU32, .fieldPtr (.inst 2) 1⟩, load 5 tU32 4, ret 6 (.inst 5)])
    [mix pBytes] .unspecified,
  -- A slice's item pointer is no part of the invariant of a view (`sliceFree`).
  coverage "carried.load.slice" (crFn #[tPSlice] #[load 1 (cr tSlice) 0, ret 2 (cU8 0)]) 1 true tPSlice,
  coverage "carried.load.array" (crFn #[tPArr] #[load 1 (cr tArr) 0, ret 2 (cU8 0)]) 1 false tPArr,
  good "carried.store.bytes" (crMem tU32 tPU32 #[load 4 tU32 2, ret 5 (.inst 4)]) [ib [1, 2, 3, 4]]
    (u32 0x04030201)]

/-! ## The pass that writes the translator's decision out (`Sem.carryProgram`)

`c.main()` calls `c.f(undefined)`; `raw` is what `UndefFlow` computes for the two. -/

/-- The run of `c.main` in the program of `funcs`, which has no registry model, after the pass. -/
def runCarried (funcs : Array Func) (args : List Value) : Zig.MemM Value :=
  letI : Models (carryProgram { funcs }) := .empty rfl
  run (carryProgram { funcs }) "c.main" args

/-- The run of `c.main` in the program of `main` and the callee `c.f(p: P) u8`. -/
def passed (name : String) (main callee : Func) (want : Outcome) (args : List Value := []) : Check :=
  ⟨name, runCarried #[{ main with name := "c.main" }, { callee with name := "c.f" }] args, want⟩

/-- A run on `withBytes`'s bytes, the second undefined. -/
def passedMem (name : String) (main : Func) (want : Outcome) : Check :=
  ⟨name, withBytes fun q => do
    Zig.storeBytes (q.elem 1 1) 1 #[.undef]
    runCarried #[{ main with name := "c.main" }] [.ptr q], want⟩

def callF (id : InstId) (t : TyId) (v : Val) : Inst := ⟨id, t, .call (.func "c.f" false none) #[v]⟩

def passChecks : List Check :=
  let part : Val := .agg tP #[cU8 3, .undef tU32]
  let whole := crFn #[] #[callF 0 tU8 (.undef tP), ret 1 (.inst 0)]
  let half := crFn #[] #[callF 0 tU8 part, ret 1 (.inst 0)]
  -- A callee that may read the parameter: `Zig.Bytes P`.
  let reader (k : Nat) (t : TyId) : Func :=
    { crFn #[tP] #[⟨1, t, .structFieldVal (.inst 0) k⟩, ret 2 (.inst 1)] with
      ret := t, raw := { insts := #[0], params := #[0], args := #[("c.f", 0)] } }
  let callers (f : Func) : Func := { f with raw := { args := #[("c.f", 0)] } }
  -- A callee that returns the bytes `v`, for a caller that carries them (or not).
  let giverOf (is : Array Inst) (v : Val) : Func :=
    { crFn #[] (is.push (ret 9 v)) with ret := tP, raw := { ret := true, callees := #["c.f"] } }
  let giver (v : Val) : Func := giverOf #[] v
  let constant (t : TyId) (v : Val) : Func := { crFn #[] #[ret 0 v] with ret := t, raw := { ret := true } }
  let nanFP (n : Val) : Val := .agg crFP #[.float tF32 0x7fc00001, n]
  let nanBits (n : Option Nat) := mix [some 1, some 0, some 0xc0, some 0x7f, n, none, none, none]
  -- The model's value of a NaN has no payload.
  let nanOpt := mix [none, none, none, none, none, none, none, none, some 1, none, none, none]
  let call0 (t : TyId) : Inst := ⟨0, t, .call (.func "c.f" false none) #[]⟩
  let taker (raw : Bool) (k : Nat) (t : TyId) : Func :=
    { crFn #[] #[call0 tP, ⟨1, t, .structFieldVal (.inst 0) k⟩, ret 2 (.inst 1)] with
      ret := t, raw := { insts := if raw then #[0] else #[], callees := #["c.f"] } }
  let tried : Func := { crFn #[] #[call0 tEU, ⟨1, tU8, .try (.inst 0) #[ret 2 (cU8 9)]⟩, ret 3 (.inst 1)] with
    raw := { insts := #[0], callees := #["c.f"] } }
  [
  passed "carry.arg.unread" whole (crFn #[tP] #[ret 1 (cU8 7)]) (.val (u8 7)),
  passed "carry.arg.part" (callers half) (reader 0 tU8) (.val (u8 3)),
  passed "carry.arg.part.undef" { callers half with ret := tU32, body := #[callF 0 tU32 part, ret 1 (.inst 0)] }
    (reader 1 tU32) (.err .unspecified),
  passed "carry.arg.whole.undef" (callers whole) (reader 0 tU8) (.err .unspecified),
  passed "carry.result" (taker true 0 tU8) (giver part) (.val (u8 3)),
  passed "carry.result.undef" (taker true 1 tU32) (giver part) (.err .unspecified),
  -- The caller decodes the result, so its undefined part is `.unspecified` even if it reads another.
  passed "carry.result.decoded" (taker false 0 tU8) (giver part) (.err .unspecified),
  passed "carry.result.decoded.value" (taker false 0 tU8) (giver (.agg tP #[cU8 3, .int tU32 4])) (.val (u8 3)),
  passed "carry.try.ok" tried { giver (.errUnionOk tEU (.undef tU8)) with ret := tEU } (.err .unspecified),
  passed "carry.try.value" tried { giver (.errUnionOk tEU (cU8 4)) with ret := tEU } (.val (u8 4)),
  passed "carry.try.err" tried { giver (.errUnionErr tEU "A") with ret := tEU } (.val (u8 9)),
  -- A NaN constant's exact bits, where the emitter writes them (`nanConstParts`): in a struct, not in an optional.
  passed "carry.nan" (constant crFP (nanFP (.undef tU8))) whole (.val (nanBits none)),
  passed "carry.nan.defined" (constant crFP (nanFP (cU8 3))) whole (.val (nanBits (some 3))),
  passed "carry.nan.opt" (constant crOFP (.optSome crOFP (nanFP (.undef tU8)))) whole (.val nanOpt),
  passed "carry.nan.wrap" { crFn #[] #[⟨0, crOFP, .wrapOptional (nanFP (.undef tU8))⟩, ret 1 (.inst 0)] with
    ret := crOFP, raw := { insts := #[0], ret := true } } whole (.val nanOpt),
  -- A plain value in a place for a carried one is its bytes: a result, an argument, the value of a block and the
  -- result of a function that returns a value.
  passed "carry.plain.result" (taker true 0 tU8) (giverOf #[⟨0, tP, .aggregateInit #[cU8 3, .int tU32 4]⟩] (.inst 0))
    (.val (u8 3)),
  passed "carry.plain.arg" { crFn #[tP] #[callF 1 tU8 (.inst 0), ret 2 (.inst 1)] with ret := tU8 } (reader 0 tU8)
    (.val (u8 3)) [.ofList [u8 3, u32 4]],
  passed "carry.plain.block" { crFn #[tP] #[⟨1, tP, .block #[⟨2, tNoret, .br 1 (.inst 0)⟩]⟩,
      ⟨3, tU8, .structFieldVal (.inst 1) 0⟩, ret 4 (.inst 3)] with raw := { insts := #[1] } } whole
    (.val (u8 3)) [.ofList [u8 3, u32 4]],
  passed "carry.plain.call" (taker true 0 tU8) { giver (.agg tP #[cU8 3, .int tU32 4]) with raw := {} } (.val (u8 3)),
  -- A load that nothing uses decodes nothing, and is still an access.
  passedMem "carry.load.unused" (crFn #[tPArr] #[load 1 tArr 0, ret 2 (cU8 7)]) (.val (u8 7)),
  passedMem "carry.load.unused.debug" (crFn #[tPArr] #[load 1 tArr 0, ⟨3, tVoid, .dbg none (some (.inst 1))⟩, ret 2 (cU8 7)])
    (.val (u8 7)),
  passedMem "carry.load.used" (crFn #[tPArr] #[load 1 tArr 0, ⟨2, tU8, .arrayElemVal (.inst 1) (cIdx 0)⟩,
    ret 3 (.inst 2)]) (.err .unspecified),
  ⟨"carry.load.unused.outside", withBytes fun q =>
    runCarried #[{ crFn #[tPArr] #[load 1 tArr 0, ret 2 (cU8 7)] with name := "c.main" }] [.ptr (q.elem 1 1)],
    .err .illegal⟩,
  -- A local whose value is carried is a stack block.
  passed "carry.local" { crFn #[] #[⟨0, tPP, .alloc⟩, store 1 0 part, load 2 tP 0,
      ⟨3, tU8, .structFieldVal (.inst 2) 0⟩, ret 4 (.inst 3)] with raw := { insts := #[2], locals := #[0] } }
    (crFn #[] #[ret 0 (cU8 0)]) (.val (u8 3)),
  passed "carry.local.undef" { crFn #[] #[⟨0, tPU32, .alloc⟩, store 1 0 (.undef tU32), load 2 tU32 0,
      ⟨3, tP, .aggregateInit #[cU8 3, .inst 2]⟩, ⟨4, tU8, .structFieldVal (.inst 3) 0⟩, ret 5 (.inst 4)] with
      raw := { insts := #[2, 3], locals := #[0] } }
    (crFn #[] #[ret 0 (cU8 0)]) (.val (u8 3)),
  passed "carry.local.value" { crFn #[] #[call0 tP, ⟨1, tPP, .alloc⟩, store 2 1 (.inst 0), load 3 tP 1,
      ⟨4, tU8, .structFieldVal (.inst 3) 0⟩, ret 5 (.inst 4)] with
      raw := { insts := #[0, 3], locals := #[1], callees := #["c.f"] } } (giver part) (.val (u8 3)),
  passed "carry.retload" (taker true 0 tU8) { crFn #[] #[⟨0, tPP, .alloc⟩, store 1 0 part, ⟨2, tNoret, .retLoad (.inst 0)⟩]
      with ret := tP, raw := { insts := #[2], locals := #[0], ret := true, callees := #["c.f"] } } (.val (u8 3))]

/-! ## The pass that reads a word for each `undefined` pointer (`Sem.undefPtrProgram`)

The oracle's words are 10, 20, 30 and 40. The outcome is the result and the number of words read. -/

def wpW : TyId := (crFn #[] #[]).types.size
def wpPW : TyId := wpW + 1
def wpEU : TyId := wpW + 2
def wpArr : TyId := wpW + 3
def wpOpt : TyId := wpW + 4
def wpTup : TyId := wpW + 5

/-- A function in the table of `crFn` with `W { a: *u32, b: *u32, n: u8 }`, `*W`, `E!*u32`, `[2]*u32`, `?W` and
the tuple `{ W, u8 }`. -/
def wpFn (params : Array TyId) (rt : TyId) (body : Array Inst) (raw : RawValues := {}) : Func :=
  let f := crFn params body
  { f with
    ret := rt, raw
    types := f.types ++ #[.struct "W" "auto" #[("a", tPU32), ("b", tPU32), ("n", tU8)], .ptr "one" false wpW,
      .errorUnion tSet tPU32, .array 2 tPU32 false, .optional wpW, .tuple #[wpW, tU8]]
    layouts := f.layouts ++ #[{ size := some 24, align := some 8, offsets := #[0, 8, 16] }, ptrLayout 8,
      { size := some 16, align := some 8 }, { size := some 16, align := some 8 },
      { size := some 32, align := some 8 }, { size := some 32, align := some 8, offsets := #[0, 24] }] }

def runWords (funcs : Array Func) : Zig.MemM Value :=
  letI : Models (carryProgram (undefPtrProgram { funcs })) := .empty rfl
  do
    modify ({ · with arbitrary := #[10, 20, 30, 40] })
    let v ← run (carryProgram (undefPtrProgram { funcs })) "c.main" []
    pure (.ofList [v, u8 (← get).arbitraryNext])

def undefPtrChecks : List Check :=
  let u : Val := .undef tPU32
  let w : Val := .agg wpW #[u, u, cU8 3]
  -- The pointer that the word `k` gives.
  let p (k : Nat) : Value := .ptr ⟨none, -1 - k⟩
  let words (name : String) (main callee : Func) (v : Value) (n : Nat) : Check :=
    ⟨"words." ++ name, runWords #[{ main with name := "c.main" }, { callee with name := "c.f" }], .val (.ofList [v, u8 n])⟩
  let none' := wpFn #[] tU8 #[ret 0 (cU8 0)]
  let call (t : TyId) (args : Array Val) : Func :=
    wpFn #[] t #[⟨0, t, .call (.func "c.f" false none) args⟩, ret 1 (.inst 0)]
  let const (t : TyId) (v : Val) (raw : RawValues := {}) : Func := wpFn #[] t #[ret 0 v] raw
  let second := wpFn #[tPU32, tPU32] tPU32 #[ret 2 (.inst 1)]
  let bytes := List.replicate 16 none ++ [some 3] ++ List.replicate 7 none
  [
  -- A word per pointer, in operand order: the arguments, and the parts of a constant.
  words "arg" (call tPU32 #[u, u]) second (p 20) 2,
  words "arg.part" (call wpW #[w, u])
    (wpFn #[wpW, tPU32] wpW #[⟨2, tPU32, .structFieldVal (.inst 0) 1⟩, ⟨3, wpW, .aggregateInit #[.inst 1, .inst 2, cU8 4]⟩,
      ret 4 (.inst 3)]) (.ofList [p 30, p 20, u8 4]) 3,
  words "result" (const wpW w) none' (.ofList [p 10, p 20, u8 3]) 2,
  words "result.opt" (const tOptP32 (.optSome tOptP32 u)) none' (.optSome (p 10)) 1,
  words "result.errunion" (const wpEU (.errUnionOk wpEU u)) none' (.errOk (p 10)) 1,
  words "result.slice" (const tSlice (.sliceConst tSlice (.undef tMany) (cIdx 2))) none' (.slice ⟨⟨none, -11⟩, 2⟩) 1,
  words "block" (wpFn #[] tPU32 #[⟨0, tPU32, .block #[⟨1, tNoret, .br 0 u⟩]⟩, ret 2 (.inst 0)]) none' (p 10) 1,
  words "branch" (wpFn #[] tPU32 #[⟨0, tVoid, .condBr (.bool false) #[ret 1 u] #[⟨2, tU64, .retAddr⟩, ret 3 u]⟩]) none' (p 20) 2,
  words "make" (wpFn #[] wpW #[⟨0, wpW, .aggregateInit #[u, u, cU8 5]⟩, ret 1 (.inst 0)]) none' (.ofList [p 10, p 20, u8 5]) 2,
  words "make.opt" (wpFn #[] tOptP32 #[⟨0, tOptP32, .wrapOptional u⟩, ret 1 (.inst 0)]) none' (.optSome (p 10)) 1,
  words "item" (wpFn #[] tPU32 #[⟨0, tPU32, .arrayElemVal (.agg wpArr #[u, u]) (cIdx 1)⟩, ret 1 (.inst 0)]) none' (p 20) 2,
  -- The bytes that a store writes are undefined: no word.
  words "store" (wpFn #[] tPU32 #[⟨0, wpPW, .alloc⟩, ⟨1, wpPW, .bitcast false (.inst 0)⟩, store 2 1 w, ret 3 u]) none' (p 10) 1,
  -- An argument with another undefined part, which no function reads (`Zig.undefArg`), reads none.
  words "arg.unread" (call tPU32 #[.agg wpW #[u, u, .undef tU8], u]) (wpFn #[wpW, tPU32] tPU32 #[ret 2 (.inst 1)]) (p 10) 1,
  -- Nor does a value that is carried as bytes: its pointers are undefined bytes.
  words "carried.arg" { call tU8 #[w] with raw := { args := #[("c.f", 0)] } }
    (wpFn #[wpW] tU8 #[⟨1, tU8, .structFieldVal (.inst 0) 2⟩, ret 2 (.inst 1)]
      { insts := #[0], params := #[0], args := #[("c.f", 0)] }) (u8 3) 0,
  words "carried.result" (const wpW w { ret := true }) none' (mix bytes) 0,
  words "carried.result.nested" (const wpTup (.agg wpTup #[w, cU8 4]) { ret := true }) none'
    (mix (bytes ++ [some 4] ++ List.replicate 7 none)) 0,
  words "carried.make" (wpFn #[] wpOpt #[⟨0, wpOpt, .wrapOptional w⟩, ret 1 (.inst 0)] { insts := #[0], ret := true }) none'
    (mix (bytes ++ [some 1] ++ List.replicate 7 none)) 0,
  -- The cast that reads the word: of an alignment that is no stricter, as the generated code reads two then.
  good "undef.cast" (wpFn #[] tPU8 #[⟨0, tPU8, .bitcast false u⟩, ret 1 (.inst 0)]) [] (.ptr ⟨none, -1⟩),
  stuckOn "undef.cast.stricter" (wpFn #[] tPU32 #[⟨0, tPU32, .bitcast false (.undef tPU8)⟩, ret 1 (.inst 0)]) [],
  coverage "undef.cast.inside" (wpFn #[] tPU8 #[⟨0, tPU8, .bitcast false u⟩]) 0 false tPU32,
  coverage "undef.cast.stricter.outside" (wpFn #[] tPU32 #[⟨0, tPU32, .bitcast false (.undef tPU8)⟩]) 0 true tPU8]

/-! ## Registry models

`arms.caller(x: u8) u8` calls one function by name. The registry names the functions `m.*` below but
`m.unregistered`; `m.body` has a body as well. -/

def modelCaller (callee : String) : Func :=
  { fn #[tU8] #[⟨1, tU8, .call (.func callee false none) #[.inst 0]⟩, ret 2 (.inst 1)] with name := "arms.caller" }

def modelBinding (symbol : String) : ModelBinding :=
  { symbol, profile := { name := "arms", schema := 11, zigVersion := "0.17.1" }, params := #[], ret := .null,
    importModule := "", implementation := "", contract := "", proof := none, termination := "total",
    errors := #[], effects := "", dependencies := #[] }

def modelProg (callee : String) : Prog where
  funcs := #[modelCaller callee, { fn #[tU8] #[ret 1 (cU8 9)] with name := "m.body" }]
  models := #["m.succ", "m.word", "m.panic", "m.bool", "m.missing", "m.body"].map modelBinding

/-- A certificate of a program with a model cannot forget its oracle: there is no default, and the oracle
of a program without a registry does not elaborate. -/
theorem models_not_forgotten : True := by
  fail_if_success have : Models (modelProg "m.succ") := inferInstance
  fail_if_success have : Models (modelProg "m.succ") := .empty rfl
  trivial

instance (callee : String) : Models (modelProg callee) where
  ext
    | "m.succ", [.int _ _ n] => pure (u8 (n.toNat + 1))
    -- A model with an effect on the memory: a word of the oracle.
    | "m.word", _ => do pure (u8 (← Zig.arbitraryWord).toNat)
    | "m.panic", _ => StateT.lift (throw .panic)
    | "m.bool", _ => pure (.bool true)
    | "m.unregistered", _ => pure (u8 1)
    | "m.body", _ => pure (u8 1)
    | _, _ => StateT.lift Sem.stuck

def runModel (callee : String) : Zig.MemM Value := do
  modify ({ · with arbitrary := #[7] })
  run (modelProg callee) "arms.caller" [u8 3]

def modelChecks : List Check := [
  ⟨"model.call", runModel "m.succ", .val (u8 4)⟩,
  ⟨"model.effect", runModel "m.word", .val (u8 7)⟩,
  ⟨"model.error", runModel "m.panic", .err .panic⟩,
  -- The names of a certified subprogram do not hold the model's.
  ⟨"model.call.on", runOn (modelProg "m.succ") ["arms.caller"] "arms.caller" [u8 3], .val (u8 4)⟩,
  -- A body of the program is its meaning.
  ⟨"model.body", runModel "m.body", .val (u8 9)⟩,
  ⟨"model.type", runModel "m.bool", .stuck⟩,
  ⟨"model.missing", runModel "m.missing", .stuck⟩,
  ⟨"model.unregistered", runModel "m.unregistered", .stuck⟩]

/-- In a concurrent function another thread can run before the model does. -/
def modelStops : Bool :=
  letI : Environment Empty (modelProg "m.succ") := .empty (by decide +kernel)
  match runConc Empty (modelProg "m.succ") [] ["arms.caller"] "arms.caller" [u8 3] 8 {} with
  | .sync .yield _ _ => true
  | _ => false

/-! ## Words of the oracle (`Mem.arbitrary`)

`@returnAddress()` is the next word. A transcendental function is an opaque function of the operand and
the next word, which `lean --run` cannot compute: `libmChecks` compares the two computations when this
file is elaborated. -/

def withWords (words : Array (BitVec 64)) (x : Zig.MemM Value) : Zig.MemM Value := do
  modify ({ · with arbitrary := words })
  x

/-- `f() = @returnAddress()` at the result type `t`. -/
def retAddrBody (t : TyId) : Array Inst := #[⟨0, t, .retAddr⟩, ret 1 (.inst 0)]

def oracleChecks : List Check := [
  -- Each call reads a new word: `9 - 4`.
  ⟨"retaddr.words", withWords #[9, 4] (exec (fn #[] #[⟨0, tU64, .retAddr⟩, ⟨1, tU64, .retAddr⟩,
    ⟨2, tU64, .arith .sub .wrap (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]) []), .val (u64 5)⟩,
  -- On a 32-bit target it is the low half.
  ⟨"retaddr.w32", withWords #[0x500000007] (exec (fn32 #[] (retAddrBody tU32)) []), .val (u32 7)⟩,
  -- Its type is the target's `usize`.
  stuckOn "retaddr.width" (fn #[] (retAddrBody tU32)) [],
  stuckOn "retaddr.w32.width" (fn32 #[] (retAddrBody tU64)) []]

/-! ## The rows of the OS model (`evalOs`)

A mapping runs over memory; a row of the scheduler or a clock (`osBoundChecks`) needs a whole run. -/

def tSl' : TyId := at' 12
def tProt : TyId := at' 13
def tI32 : TyId := at' 14
def tPI32 : TyId := at' 15

/-- A function of the target OS `os` with the types `error{A, B}![]u8`, `PROT` (a packed struct from Zig 0.16
on), `i32` and `*i32`. -/
def osfn (os : String) (body : Array Inst) (params : Array TyId := #[]) : Func :=
  let f := afn params body { llvm .v0_17_1 with os }
  { f with
    targetOs := os
    types := f.types ++ #[.errorUnion tSet tSlice, .struct "PROT" "packed" #[("bits", tU32)], .int true 32,
      .ptr "one" false tI32]
    layouts := f.layouts ++ #[{ size := some 24, align := some 8 }, { size := some 4, align := some 4 },
      { size := some 4, align := some 4 }, ptrLayout 4] }

def ocall (id : InstId) (t : TyId) (name : String) (args : Array Val) : Inst := ⟨id, t, .call (.func name false) args⟩

/-- `%k = posix.mmap(null, len, prot, flags, -1, 0)`, and its slice, pointer in `%k+1`, `%k+2`. -/
def mapI (k : InstId) (len : Int := 3) (flags : Int := 0x22) (prot : Val := .agg tProt #[cU32 3]) : Array Inst := #[
  ocall k tSl' "posix.mmap" #[.optNull tOptP, cIdx len, prot, cU32 flags, .int tI32 (-1), cIdx 0],
  ⟨k + 1, tSlice, .errPayload (.inst k)⟩, ⟨k + 2, tMany, .slicePtr (.inst (k + 1))⟩]

def osCheck (name : String) (body : Array Inst) (want : Outcome) (os : String := "linux") : Check :=
  ⟨name, exec (osfn os body) [], want⟩

def osChecks : List Check := [
  -- A new mapping is zero and takes a store.
  osCheck "os.mmap" (mapI 0 ++ #[store 3 2 (cU8 7), load 4 tU8 2, ret 5 (.inst 4)]) (.val (u8 7)),
  osCheck "os.mmap.zero" (mapI 0 ++ #[load 4 tU8 2, ret 5 (.inst 4)]) (.val (u8 0)),
  osCheck "os.mmap.prot.int" (mapI 0 (prot := cU32 3) ++ #[load 4 tU8 2, ret 5 (.inst 4)]) (.val (u8 0)),
  -- The flags are the target's.
  osCheck "os.mmap.macos" (mapI 0 (flags := 0x1002) ++ #[load 4 tU8 2, ret 5 (.inst 4)]) (.val (u8 0)) "macos",
  osCheck "os.mmap.macos.flags" (mapI 0 ++ #[ret 5 (cU8 0)]) (.err .unspecified) "macos",
  osCheck "os.mmap.empty" (mapI 0 (len := 0) ++ #[ret 5 (cU8 0)]) (.err .illegal),
  -- A target without a model has none here.
  osCheck "os.mmap.target" (mapI 0 ++ #[ret 5 (cU8 0)]) .stuck "freebsd",
  osCheck "os.munmap" (mapI 0 ++ #[ocall 3 tVoid "posix.munmap" #[.inst 1], ret 5 (cU8 1)]) (.val (u8 1)),
  osCheck "os.munmap.use" (mapI 0 ++ #[ocall 3 tVoid "posix.munmap" #[.inst 1], load 4 tU8 2, ret 5 (.inst 4)])
    (.err .illegal),
  -- A growth keeps the bytes; macOS has no `mremap`.
  osCheck "os.mremap" (mapI 0 ++ #[store 3 2 (cU8 7), ⟨4, tOptP, .bitcast false (.inst 2)⟩,
    ocall 5 tSl' "posix.mremap" #[.inst 4, cIdx 3, cIdx 9000, cU32 1, .optNull tOptP],
    ⟨6, tSlice, .errPayload (.inst 5)⟩, ⟨7, tU8, .sliceElemVal (.inst 6) (cIdx 0)⟩, ret 8 (.inst 7)]) (.val (u8 7)),
  -- `errno` is one cell of the thread, in both forms of libc.
  osCheck "os.errno" #[ocall 0 tPI32 "extern:__errno_location" #[], store 1 0 (.int tI32 5),
    ocall 2 tPI32 "extern:__errno_location" #[], load 3 tI32 2, ⟨4, tU8, .intCast false (.inst 3)⟩, ret 5 (.inst 4)] (.val (u8 5)),
  osCheck "os.errno.macos" #[ocall 0 tPI32 "extern:__error" #[], store 1 0 (.int tI32 5),
    ocall 2 tPI32 "extern:__error" #[], load 3 tI32 2, ⟨4, tU8, .intCast false (.inst 3)⟩, ret 5 (.inst 4)] (.val (u8 5)) "macos",
  -- A row of the scheduler has no meaning in a body over memory.
  osCheck "os.yield.sequential" #[ocall 0 tU64 "os.linux.sched_yield" #[], ret 1 (cU8 0)] .stuck]

/-- `clock_gettime` of the clock `clk` into the 16 bytes of `g`, twice, then the nanoseconds: the reads of
`Zig.Os.Env.example` are 0 and 1. -/
def clockTwice (t : TyId) (name : String) (clk : Val) : Array Inst :=
  let get (k : InstId) := bcall k t name #[clk, .inst 1]
  #[get 10, get 11, ⟨12, tMany, .bitcast false (.inst 1)⟩, ⟨13, tPU8, .elemPtr (.inst 12) (cIdx 8)⟩,
    load 14 tU8 13, ret 15 (.inst 14)]

def lockCall (id : InstId) (t : TyId) (name : String) : Inst := bcall id t ("extern:os_unfair_lock_" ++ name) #[.inst 0]

/-- The rows of the scheduler: whole runs over every schedule. -/
def osBoundChecks : List Whole := [
  { name := "os.yield", main := #[bcall 10 tU64 "os.linux.sched_yield" #[], ret 11 (.inst 10)], want := [.val (u64 0)] },
  { name := "os.yield.macos", main := #[bcall 10 (at' 22) "extern:sched_yield" #[], ret 11 (.inst 10)],
    want := [.val (.int true 32 0)] },
  { name := "os.clock", main := clockTwice tU64 "os.linux.clock_gettime" (.agg (at' 21) #[cU32 1]), want := [.val (u8 1)] },
  { name := "os.clock.macos", main := clockTwice (at' 22) "extern:clock_gettime" (.agg (at' 21) #[cU32 8]), want := [.val (u8 1)] },
  -- The clocks have the target's numbers.
  { name := "os.clock.number", main := clockTwice tU64 "os.linux.clock_gettime" (.agg (at' 21) #[cU32 8]),
    want := [.err .unspecified] },
  -- `clockid_t` is an enum with a `_`: a tag without a name is a value too, here of a clock without a model.
  { name := "os.clock.enum", main := clockTwice tU64 "os.linux.clock_gettime" (.enumTag (at' 23) 1),
    want := [.val (u8 1)] },
  { name := "os.clock.enum.open", main := clockTwice tU64 "os.linux.clock_gettime" (.enumTag (at' 23) 8),
    want := [.err .unspecified] },
  -- Without the `_` it is no value.
  { name := "os.clock.enum.unnamed", main := clockTwice tU64 "os.linux.clock_gettime" (.enumTag (at' 24) 8),
    want := [.stuck] },
  -- The word is not the expected one.
  { name := "os.futex.miss", main := #[bcall 10 tU64 "os.linux.futex_4arg"
      #[.inst 0, .agg (at' 21) #[cU32 0x80], cU32 5, .optNull tOptP], ret 11 (.inst 10)],
    want := [.val (.int false 64 (-11))] },
  { name := "os.futex.wake.none", main := #[bcall 10 tU64 "os.linux.futex_3arg"
      #[.inst 0, .agg (at' 21) #[cU32 0x81], cU32 1], ret 11 (.inst 10)], want := [.val (u64 0)] },
  { name := "os.unfair.held", main := #[lockCall 10 tVoid "lock", lockCall 11 tBool "trylock", ret 12 (.inst 11)],
    want := [.val (.bool false)] },
  { name := "os.unfair.unlock", main := #[lockCall 10 tVoid "lock", lockCall 11 tVoid "unlock", lockCall 12 tBool "trylock",
      ret 13 (.inst 12)], want := [.val (.bool true)] },
  -- The CPU mask of the run's environment, into a set below 1024 bits (SemEnvArms.lean has the sequential calls).
  { name := "os.getaffinity", main := #[bcall 10 (at' 22) "extern:sched_getaffinity" #[.int (at' 22) 0, cIdx 16, .inst 1]] ++
      ok3, want := [.err .unspecified] }]

/-- The two computations are the same in every memory. -/
def sameRun {x y : Zig.MemM Value} (_ : ∀ m, x.run m = y.run m) : Bool := true

def zigF64 (bits : Nat) : Zig.Float .f64 := ⟨BitVec.ofNat _ bits⟩
def zigF32 (bits : Nat) : Zig.Float .f32 := ⟨BitVec.ofNat _ bits⟩

/-- The one instruction `op` at the type `t` of a function with the libm key `k`, on the operand `v`. -/
def libmInst (dl : Dialect) (op : LibmOp) (t : TyId) (v : Value) : Zig.MemM Value :=
  evalMem { withDialect dl (un t t (.libm op)) with libmKey := some "k" } (Env.set (fun _ => none) 0 t v)
    ⟨1, t, .libm op (.inst 0)⟩

/-- A build whose compiler computes no call itself (`Dialect.libmFolds`). -/
def selfHosted : Dialect := { Dialect.ofVersion .v0_17_1 with backend := "stage2_x86_64" }

set_option maxRecDepth 8000 in
def libmChecks : List (String × Bool) := [
  ("libm.scalar", by first
    | exact sameRun (x := libmInst (.ofVersion .v0_17_1) .sin tF64 d1)
        (y := do pure (.float .f64 (← Zig.Float.libmCall ⟨"k", true⟩ .sin (zigF64 0x3FF0000000000000))))
        fun _ => rfl
    | exact false),
  ("libm.no.folds", by first
    | exact sameRun (x := libmInst selfHosted .log2 tF64 d2)
        (y := do pure (.float .f64 (← Zig.Float.libmCall ⟨"k", false⟩ .log2 (zigF64 0x4000000000000000))))
        fun _ => rfl
    | exact false),
  -- One call for each lane, lane 0 first.
  ("libm.lanes", by first
    | exact sameRun (x := libmInst (.ofVersion .v0_17_1) .exp tV2F32 (vS32 [s1, s2]))
        (y := do
          let a ← Zig.Float.libmCall ⟨"k", true⟩ .exp (zigF32 s1)
          let b ← Zig.Float.libmCall ⟨"k", true⟩ .exp (zigF32 s2)
          pure (.ofList [.float .f32 a, .float .f32 b]))
        fun _ => rfl
    | exact false),
  -- A noncanonical `f80` is unspecified where `f80` is soft-float (no call then).
  ("libm.f80.unnormal.aarch64", by first
    | exact sameRun (x := libmInst aarch64 .sin tF80 (fv .f80 0x3FFF0000000000000000))
        (y := StateT.lift (throw .unspecified)) fun _ => rfl
    | exact false)]

/-! ## Calls through a function pointer (`callPtr`, `Program.fnAt`)

Whole programs (`run`) from their memory at program start: `fp.main` calls the pointer. The blocks: 0
`fp.add3` and 1 `fp.dbl` of the type `fn (u8) u8`, 2 `fp.wide` of `fn (u32) u8`, 3 a byte, 4 the constant
`V { a: &fp.add3, b: &fp.dbl }`, 5 `fp.gone`, a `fn (u8) u8` without a body in the program. -/

def tF1 : TyId := at' 0
def tF2 : TyId := at' 1
def tPF1 : TyId := at' 2
def tPPF1 : TyId := at' 3
def tV : TyId := at' 4
def tPV : TyId := at' 5

structure FnProg where
  d : Dialect := llvm .v0_17_1
  params : Array TyId := #[tU8]
  /-- The function types that a registry opens. -/
  opens : Array String := #[]
  abi : Array AbiCall := #[]
  io : IoModel := .std
  /-- The parameter's type of `fp.wide` (its function type stays `fn (u32) u8`). -/
  wide : TyId := tU32
  /-- Without `withGlobals`: no global has a block. -/
  bare : Bool := false
  /-- The registry has a model of `fp.gone`. -/
  model : Bool := false
  /-- The exported result type of `fn (u8) u8`; `none`: its calling convention is `auto`. -/
  result : Option TyId := none

def fnProg (c : FnProg) (body : Array Inst) : Program :=
  let word := c.d.ptrBytes
  let ptr (a : Nat) : Layout := { size := some word, align := some word, ptrAlign := some a }
  let func (n : String) (t : TyId) := gNamed n true t (some (.func n false))
  let f (name : String) (params : Array TyId) (body : Array Inst) : Func :=
    { fn params body with
      name, dialect := c.d, openFnTys := c.opens, abiCalls := c.abi, ioModel := c.io,
      fnTypes := #[{ ty := tF2, cc := "x86_64_sysv", isC := true, varargs := false, params := #[], ret := some tBool },
        { ty := tF1, cc := if c.result.isSome then "x86_64_sysv" else "auto", isC := c.result.isSome, varargs := false,
          params := #[], ret := c.result }],
      types := types ++ #[.other "fn (u8) u8", .other "fn (u32) u8", .ptr "one" true tF1, .ptr "one" true tPF1,
        .struct "V" "auto" #[("a", tPF1), ("b", tPF1)], .ptr "one" true tV],
      layouts := layouts ++ #[{}, {}, ptr 1, ptr word,
        { size := some (2 * word), align := some word, offsets := #[0, word] }, ptr word],
      globals := #[func "fp.add3" tF1, func "fp.dbl" tF1, func "fp.wide" tF2, gNamed "d" false tU8 (some (cU8 1)),
        gNamed "vt" true tV (some (.agg tV #[gptr tPF1 0, gptr tPF1 1])), func "fp.gone" tF1] }
  { models := if c.model then #[modelBinding "fp.gone"] else #[]
    funcs := #[f "fp.main" c.params body,
      f "fp.add3" #[tU8] #[⟨1, tU8, .arith .add .wrap (.inst 0) (cU8 3)⟩, ret 2 (.inst 1)],
      f "fp.dbl" #[tU8] #[⟨1, tU8, .arith .add .wrap (.inst 0) (.inst 0)⟩, ret 2 (.inst 1)],
      f "fp.wide" #[c.wide] #[ret 1 (cU8 77)]] }

/-- The function `name` of a program without a registry model. -/
def runPlain (q : Program) (name : String) (args : List Value) : Zig.MemM Value :=
  if h : q.models.size = 0 then
    letI : Models q := .empty (Array.size_eq_zero_iff.1 h)
    run q name args
  else StateT.lift Sem.stuck

/-- `runPlain` from the program's memory at its start. -/
def runStart (p : Program) (name : String) (args : List Value) : Zig.MemM Value :=
  match withGlobals p with
  | .ok s => match s.mem .fresh with
    | some m => do set m; runPlain s.prog name args
    | none => StateT.lift Sem.stuck
  | .error _ => StateT.lift Sem.stuck

def fnRun (c : FnProg) (body : Array Inst) (args : List Value) : Zig.MemM Value :=
  let p := fnProg c body
  if c.bare then runPlain p "fp.main" args else runStart p "fp.main" args

/-- `fp.main(f, 5) = f(5)` for the pointer `f`, at the parameter type `*const fn (u8) u8`. -/
def fnParam (name : String) (q : Zig.Ptr) (want : Outcome) (c : FnProg := {}) : Check :=
  ⟨name, fnRun { c with params := #[tPF1, tU8] } #[⟨2, tU8, .call (.inst 0) #[.inst 1]⟩, ret 3 (.inst 2)]
    [.ptr q, u8 5], want⟩

/-- The model of `fp.gone`: it adds 100. -/
def goneModel : Oracle
  | "fp.gone", [.int _ _ n] => pure (u8 (n.toNat + 100))
  | _, _ => StateT.lift Sem.stuck

/-- `fnParam` in a program whose registry has a model `ext` of `fp.gone`, whose function type has the exported
result type `result`. -/
def fnModel (name : String) (q : Zig.Ptr) (want : Outcome) (c : FnProg := {}) (ext : Oracle := goneModel)
    (result : Option TyId := some tU8) (part : Option TyId := none)
    (body : Array Inst := #[⟨2, tU8, .call (.inst 0) #[.inst 1]⟩, ret 3 (.inst 2)]) : Check :=
  let p := fnProg { c with params := #[tPF1, tU8], model := true, result } body
  -- In `fp.main` the result type is `part`, without a layout.
  let p := part.elim p fun t => { p with funcs := p.funcs.map fun f => if f.name == "fp.main" then
    { f with fnTypes := f.fnTypes.map ({ · with ret := some t }), layouts := f.layouts.set! t {} } else f }
  ⟨name, match withGlobals p with
    | .ok s => match s.mem .fresh with
      | some m => do set m; letI : Models s.prog := ⟨ext⟩; run s.prog "fp.main" [.ptr q, u8 5]
      | none => StateT.lift Sem.stuck
    | .error _ => StateT.lift Sem.stuck, want⟩

/-- `op(x, &fp.dbl)` at the type `ty` (`*const fn (u8) u8` or its optional) without an alignment. -/
def fnCmp (name : String) (ty : Ty) (op : CmpOp) (x : Value) (want : Bool) : Check :=
  let t := at' 6
  let word : Layout := { size := some 8, align := some 8 }
  let y : Value := match ty with | .optional _ => .optSome (.ptr ⟨some 1, 0⟩) | _ => .ptr ⟨some 1, 0⟩
  let p := fnProg { params := #[t, t] } #[⟨2, tBool, .cmp op (.inst 0) (.inst 1)⟩,
    ⟨3, tNoret, .condBr (.inst 2) #[ret 4 (cU8 1)] #[ret 5 (cU8 0)]⟩]
  let p := { p with funcs := p.funcs.map fun f =>
    { f with types := f.types.push ty, layouts := (f.layouts.set! tPF1 word).push word } }
  ⟨name, runStart p "fp.main" [x, y], .val (u8 (if want then 1 else 0))⟩

/-- An environment of `fnProg`: the function of the open type `fn (u8) u8` at the address `a` adds `a`; the one
at 1 gives a value of another type, the one at 2 panics, and the one at the data block 3 is `x * 3`. -/
@[instance_reducible] def openEnv (p : Program) : Environment Empty p where
  ext tn args := Zig.ConcM.liftMem (match tn, args with
    | "fn (u8) u8", [.ptr ⟨none, 1⟩, .int ..] => pure (.bool true)
    | "fn (u8) u8", [.ptr ⟨none, 2⟩, .int ..] => StateT.lift (throw .panic)
    | "fn (u8) u8", [.ptr ⟨none, .ofNat a⟩, .int _ _ x] => pure (u8 (x.toNat + a))
    | "fn (u8) u8", [.ptr ⟨some 3, 0⟩, .int _ _ x] => pure (u8 (x.toNat * 3))
    | _, _ => StateT.lift Sem.stuck)

/-- `fnParam` in a concurrent function of a program that opens `fn (u8) u8`, with the environment `openEnv`.
`rename`: the program names `fp.wide` so. -/
def fnOpen (name : String) (q : Zig.Ptr) (want : Outcome) (rename : String := "fp.wide") : Check :=
  let p := fnProg { params := #[tPF1, tU8], opens := #["fn (u8) u8"] }
    #[⟨2, tU8, .call (.inst 0) #[.inst 1]⟩, ret 3 (.inst 2)]
  let p := { p with funcs := p.funcs.map fun f => if f.name == "fp.wide" then { f with name := rename } else f }
  ⟨name, match withGlobals p with
    | .ok s => fun _ => match s.mem .fresh with
      | some m₀ =>
        if h : s.prog.models.size = 0 then
          letI : Models s.prog := .empty (Array.size_eq_zero_iff.1 h)
          letI := openEnv s.prog
          match runConc Empty s.prog (s.prog.funcs.toList.map (·.name)) ["fp.main"] "fp.main" [.ptr q, u8 5] 8 m₀ with
          | .leaf r => ExceptT.mk r
          | .sync .. => Sem.stuck
        else Sem.stuck
      | _ => Sem.stuck
    | .error _ => StateT.lift Sem.stuck, want⟩

/-- `fnParam` after `carryProgram`, where `fp.add3` and `fp.main` return bytes and `fp.dbl` a value. -/
def fnCarried (name : String) (q : Zig.Ptr) (want : Outcome) : Check :=
  let raw : RawValues := { callees := #["fp.add3"] }
  let start (p : Program) : Zig.MemM Value :=
    -- Without the last global, `fp.gone`: a call that can reach a function outside the program has no known targets.
    let p := { p with funcs := p.funcs.map fun f =>
      let f := { f with globals := f.globals.pop }
      if f.name == "fp.main" then { f with raw := { raw with insts := #[2], ret := true } }
      else if f.name == "fp.add3" then { f with raw := { raw with ret := true } } else f }
    if h : (carryProgram p).models.size = 0 then
      letI : Models (carryProgram p) := .empty (Array.size_eq_zero_iff.1 h)
      run (carryProgram p) "fp.main" [.ptr q, u8 5]
    else StateT.lift Sem.stuck
  ⟨name, match withGlobals (fnProg { params := #[tPF1, tU8] } #[⟨2, tU8, .call (.inst 0) #[.inst 1]⟩, ret 3 (.inst 2)]) with
    | .ok s => match s.mem .fresh with
      | some m => do set m; start s.prog
      | none => StateT.lift Sem.stuck
    | .error _ => StateT.lift Sem.stuck, want⟩

/-- Is an `undefined` pointer still an argument of the call of `fp.add3` or `fp.dbl` after the passes, where
`fp.add3`, and `fp.dbl` if `both`, takes bytes? The callee that takes none would read a word. -/
def fnUndefArg (name : String) (both : Bool) (want : Bool) : Check :=
  let raws := if both then #["fp.add3", "fp.dbl"] else #["fp.add3"]
  let p := fnProg { params := #[tPF1] } #[⟨1, tU8, .call (.inst 0) #[.undef tPU32]⟩, ret 2 (.inst 1)]
  let p := { p with funcs := p.funcs.map fun f => { f with
    globals := f.globals.pop
    raw := { args := raws.map (·, 0), params := if raws.contains f.name then #[0] else #[] } } }
  ⟨name, pure (.bool ((carryProgram (undefPtrProgram p)).funcs.any fun f => f.allInsts.any fun i => match i.op with
    | .call _ args => args.any (·.isUndef)
    | _ => false)), .val (.bool want)⟩

/-- `vt.b(5)`: the pointer is loaded from a field of a constant table. -/
def fnField (name : String) (d : Dialect) : Check :=
  ⟨name, fnRun { d } #[⟨1, tPPF1, .fieldPtr (gptr tPV 4) 1⟩, load 2 tPF1 1, ⟨3, tU8, .call (.inst 2) #[.inst 0]⟩,
    ret 4 (.inst 3)] [u8 5], .val (u8 10)⟩

/-- Whether an indirect call through a `*const fn (u8) u8` has a reason to be outside (`fnTypeReason`). -/
def fnOutside (name : String) (c : FnProg) (want : Bool) (gone : Bool := false) (bytes : Bool := false) : Check :=
  let p := fnProg c #[]
  -- `fp.dbl` returns the bytes of its value.
  let p := if bytes then { p with funcs := p.funcs.map fun f =>
    if f.name == "fp.dbl" then { f with ret := f.types.size + 1 + f.ret } else f } else p
  let p := if c.bare then p else (withGlobals p).toOption.elim p (·.prog)
  -- With `fp.gone` the call can leave the program.
  let p := if gone then p else { p with funcs := p.funcs.map fun f => { f with globals := f.globals.pop } }
  ⟨name, pure (.bool (p.funcs[0]?.bind (p.fnTypeReason · tPF1)).isSome),.val (.bool want)⟩

def fnChecks : List Check :=
  let via : AbiCall := { callee := "fp.wide", via := some "fn (u8) u8", params := #[none], ret := none }
  let viaOther : AbiCall := { via with via := some "fn (u16) u8" }
  [⟨"fn.const", fnRun {} #[⟨1, tU8, .call (gptr tPF1 0) #[.inst 0]⟩, ret 2 (.inst 1)] [u8 5], .val (u8 8)⟩,
  fnParam "fn.param.first" ⟨some 0, 0⟩ (.val (u8 8)), fnParam "fn.param.second" ⟨some 1, 0⟩ (.val (u8 10)),
  -- The result is the call's value, and the callee runs once per call.
  ⟨"fn.twice", fnRun { params := #[tPF1, tU8] } #[⟨2, tU8, .call (.inst 0) #[.inst 1]⟩,
    ⟨3, tU8, .call (.inst 0) #[.inst 2]⟩, ret 4 (.inst 3)] [.ptr ⟨some 1, 0⟩, u8 5], .val (u8 20)⟩,
  -- One of the two functions returns bytes, so the call gives the bytes of the other one's value too.
  fnCarried "fn.carried.bytes" ⟨some 0, 0⟩ (.val (mix [some 8])),
  fnCarried "fn.carried.value" ⟨some 1, 0⟩ (.val (mix [some 10])),
  fnUndefArg "fn.undef.mixed" false true, fnUndefArg "fn.undef.carried" true false,
  -- No function of the type: another signature, another offset, data, no block.
  fnParam "fn.signature" ⟨some 2, 0⟩ (.err .illegal), fnParam "fn.offset" ⟨some 0, 1⟩ (.err .illegal),
  fnParam "fn.data" ⟨some 3, 0⟩ (.err .illegal), fnParam "fn.null" Zig.Ptr.null (.err .illegal),
  fnParam "fn.address" ⟨none, 4096⟩ (.err .illegal), fnParam "fn.dangling" ⟨some 99, 0⟩ (.err .illegal),
  -- An open interface: the program's functions are its own, any other address is the environment's.
  fnParam "fn.open.own" ⟨some 1, 0⟩ (.val (u8 10)) { opens := #["fn (u8) u8"] },
  fnParam "fn.open.other" ⟨some 2, 0⟩ .stuck { opens := #["fn (u8) u8"] },
    -- That was a run over memory, which has no environment; `fp.main` as a concurrent function has one.
    fnOpen "open.env" ⟨none, 20⟩ (.val (u8 25)), fnOpen "open.env.data" ⟨some 3, 0⟩ (.val (u8 15)),
    fnOpen "open.own" ⟨some 1, 0⟩ (.val (u8 10)), fnOpen "open.env.type" ⟨none, 1⟩ .stuck,
    fnOpen "open.env.panic" ⟨none, 2⟩ (.err .panic), fnOpen "open.env.unknown" ⟨some 99, 0⟩ .stuck,
    -- A function with the type's name: a call by that name would be the function's.
    fnOpen "open.name" ⟨none, 20⟩ .stuck (rename := "fn (u8) u8"),
  fnParam "fn.open.elsewhere" ⟨some 2, 0⟩ (.err .illegal) { opens := #["fn (u32) u8"] },
  -- A function of another type, whose pointer an extern call converted to this type or to another one.
  fnParam "fn.converted" ⟨some 2, 0⟩ (.val (u8 77)) { abi := #[via], wide := tU8 },
  fnParam "fn.converted.own" ⟨some 1, 0⟩ (.val (u8 10)) { abi := #[via] },
  fnParam "fn.converted.elsewhere" ⟨some 2, 0⟩ (.err .illegal) { abi := #[viaOther] },
  -- (of a function whose address no global has)
  fnParam "fn.converted.untaken" ⟨some 1, 0⟩ .stuck { abi := #[{ via with callee := "fp.none" }] },
  -- A function without a body: cut at the `std.Io` interface it is illegal, else unknown.
  fnParam "fn.cut" ⟨some 5, 0⟩ (.err .illegal) { io := .translated },
  fnParam "fn.outside" ⟨some 5, 0⟩ .stuck,
  -- Function pointers compare by address: the export has no alignment for their type.
  fnCmp "fn.equal" (.ptr "one" true tF1) .eq (.ptr ⟨some 1, 0⟩) true,
  fnCmp "fn.equal.other" (.ptr "one" true tF1) .eq (.ptr ⟨some 0, 0⟩) false,
  fnCmp "fn.unequal" (.ptr "one" true tF1) .ne (.ptr ⟨some 0, 0⟩) true,
  fnCmp "fn.equal.opt" (.optional tPF1) .eq (.optSome (.ptr ⟨some 1, 0⟩)) true,
  fnCmp "fn.equal.opt.null" (.optional tPF1) .eq .optNone false,
  fnCmp "fn.unequal.opt" (.optional tPF1) .ne (.optSome (.ptr ⟨some 0, 0⟩)) true,
  -- Without the blocks of the globals no address tells which function it is.
  fnParam "fn.no.blocks" ⟨some 0, 0⟩ .stuck { bare := true },
  fnOutside "fn.reason.none" {} false, fnOutside "fn.reason.gone" {} true (gone := true),
  fnOutside "fn.reason.cut" { io := .translated } false (gone := true),
  fnOutside "fn.reason.open" { opens := #["fn (u8) u8"] } false, fnOutside "fn.reason.converted" { abi := #[via] } false,
  fnOutside "fn.reason.blocks" { bare := true } true,
  -- A registry model is behind its address, and only there.
  fnModel "fn.model" ⟨some 5, 0⟩ (.val (u8 105)), fnModel "fn.model.own" ⟨some 1, 0⟩ (.val (u8 10)),
  fnModel "fn.model.offset" ⟨some 5, 1⟩ (.err .illegal), fnModel "fn.model.null" Zig.Ptr.null (.err .illegal),
  fnModel "fn.model.signature" ⟨some 2, 0⟩ (.err .illegal), fnModel "fn.model.data" ⟨some 3, 0⟩ (.err .illegal),
  fnModel "fn.model.dangling" ⟨some 99, 0⟩ (.err .illegal),
  fnModel "fn.model.panic" ⟨some 5, 0⟩ (.err .panic) (ext := fun _ _ => StateT.lift (throw .panic)),
  -- In a type that the registry opens the model stays the function at its address.
  fnModel "fn.model.open" ⟨some 5, 0⟩ (.val (u8 105)) { opens := #["fn (u8) u8"] },
  -- The answer has the type of the signature.
  fnModel "fn.model.type" ⟨some 5, 0⟩ .stuck (ext := fun _ _ => pure (.bool true)),
  fnModel "fn.model.whole" ⟨some 5, 0⟩ (.val (u8 105)) (part := some tF1),
  fnModel "fn.model.pointer" ⟨some 5, 0⟩ (.val (u8 105)) (part := some (at' 5)),
  -- Without a result type in the export the type is that of a direct call, if there is one.
  fnModel "fn.model.auto" ⟨some 5, 0⟩ .stuck (result := none),
  fnModel "fn.model.auto.direct" ⟨some 5, 0⟩ (.val (u8 205)) (result := none)
    (body := #[⟨2, tU8, .call (.func "fp.gone" false none) #[.inst 1]⟩, ⟨3, tU8, .call (.inst 0) #[.inst 2]⟩,
      ret 4 (.inst 3)]),
  fnOutside "fn.reason.model" { model := true, result := some tU8 } false (gone := true),
  fnOutside "fn.reason.model.auto" { model := true } true (gone := true),
  fnOutside "fn.reason.model.cut" { model := true, result := some tU8, io := .translated } true (gone := true),
  fnOutside "fn.reason.model.bytes" { model := true, result := some tU8 } true (gone := true) (bytes := true),
  fnOutside "fn.reason.bytes" {} false (bytes := true)] ++
  [("0.14.1", llvm .v0_14_1), ("0.15.2", llvm .v0_15_2), ("0.16.0", llvm .v0_16_0), ("0.17.1", llvm .v0_17_1),
    ("be", be64), ("32", le32)].map fun (n, d) => fnField s!"fn.field.{n}" d

/-! ## The C-ABI conversions of a call (`abiConv`, `callFn`)

The conversion of one pointer value in a memory with one stack block, the bytes 1 2 0 3 at an address that
4 divides; then whole programs. Their blocks: 0 `ab.item(x: *u8) = x.*` and 1 `ab.seven(x: *u8) = 7`, of the
type `fn (*u8) u8`; 2 `ab.none(x: ?*u8) = x == null`, of `fn (?*u8) u8`; 3 `ab.same(x: ?*u8) = x`, of
`fn (?*u8) ?*u8`; 4 `ab.second(k: u8, x: *u8) = x.*`, of `fn (u8, *u8) u8`; 5 the bytes 41 42 43 44. -/

def abiArm (name : String) (c : AbiPtrConv) (v : Value) (want : Outcome) : Check :=
  ⟨name, do
    let p ← Zig.allocStack 4 4
    for (k, b) in [(0, 1), (1, 2), (2, 0), (3, 3)] do Zig.store 1 (p.add k) (BitVec.ofNat 8 b)
    abiConv c v, want⟩

/-- `*u8` where the call has `?*u8`. -/
def optToPlain : AbiPtrConv := { src := .optional, dst := .plain, align := 1, sentinel := none }

def abiArmChecks : List Check :=
  let at' (off : Int) : Value := .ptr ⟨some 0, off⟩
  let null : Value := .ptr Zig.Ptr.null
  let plain : AbiPtrConv := { optToPlain with src := .plain }
  let cToC : AbiPtrConv := { plain with src := .nullable, dst := .nullable }
  [abiArm "abi.same" plain (at' 1) (.val (at' 1)),
  abiArm "abi.opt.plain" optToPlain (.optSome (at' 1)) (.val (at' 1)),
  abiArm "abi.opt.plain.null" optToPlain .optNone (.err .illegal),
  abiArm "abi.opt.nullable.null" { optToPlain with dst := .nullable } .optNone (.val null),
  abiArm "abi.nullable.plain" { cToC with dst := .plain } (at' 2) (.val (at' 2)),
  abiArm "abi.nullable.plain.null" { cToC with dst := .plain } null (.err .illegal),
  abiArm "abi.nullable.opt" { cToC with dst := .optional } (at' 3) (.val (.optSome (at' 3))),
  abiArm "abi.nullable.opt.null" { cToC with dst := .optional } null (.val .optNone),
  -- The alignment and the sentinel are asserted of a pointer that is not null.
  abiArm "abi.align" { plain with align := 4 } (at' 0) (.val (at' 0)),
  abiArm "abi.align.off" { plain with align := 4 } (at' 2) (.err .illegal),
  abiArm "abi.align.null" { cToC with align := 4 } null (.val null),
  abiArm "abi.sentinel" { plain with sentinel := some 0 } (at' 1) (.val (at' 1)),
  abiArm "abi.sentinel.none" { plain with sentinel := some 0 } (at' 3) (.err .illegal),
  abiArm "abi.sentinel.value" { plain with sentinel := some 3 } (at' 3) (.val (at' 3)),
  abiArm "abi.sentinel.opt" { optToPlain with dst := .optional, sentinel := some 3 } .optNone (.val .optNone),
  -- A value of another form than the source's.
  abiArm "abi.form" optToPlain (at' 1) .stuck,
  abiArm "abi.form.opt" { plain with dst := .optional } (.optSome (at' 1)) .stuck]

/-- `ab.main` of the parameters `params` with the conversions `abi`, run on `args`. -/
def abiProg (name : String) (abi : Array AbiCall) (params : Array TyId) (body : Array Inst) (args : List Value)
    (want : Outcome) (d : Dialect := llvm .v0_17_1) : Check :=
  let word := d.ptrBytes
  let func (n : String) (t : TyId) := gNamed n true t (some (.func n false))
  let f (name : String) (params : Array TyId) (ret : TyId) (body : Array Inst) : Func :=
    { fn params body with
      name, ret, dialect := d, abiCalls := if name == "ab.main" then abi else #[],
      types := types ++ #[.other "fn (*u8) u8", .other "fn (?*u8) u8", .other "fn (?*u8) ?*u8",
        .other "fn (u8, *u8) u8", .other "fn (?*u8) *u8", .ptr "one" true (at' 1), .ptr "one" true (at' 4)],
      layouts := layouts ++ Array.replicate 5 {} ++
        Array.replicate 2 { size := some word, align := some word, ptrAlign := some 1 }
      globals := #[func "ab.item" (at' 0), func "ab.seven" (at' 0), func "ab.none" (at' 1), func "ab.same" (at' 2),
        func "ab.second" (at' 3), gNamed "bytes" true tArr (some (gArr 41 42 43 44))] }
  let p : Program := { funcs := #[f "ab.main" params tU8 body,
    f "ab.item" #[tPU8] tU8 #[load 1 tU8 0, ret 2 (.inst 1)], f "ab.seven" #[tPU8] tU8 #[ret 1 (cU8 7)],
    f "ab.none" #[tOptP] tU8 #[⟨1, tBool, .isNull (.inst 0)⟩,
      ⟨2, tNoret, .condBr (.inst 1) #[ret 3 (cU8 1)] #[ret 4 (cU8 0)]⟩],
    f "ab.same" #[tOptP] tOptP #[ret 1 (.inst 0)],
    f "ab.second" #[tU8, tPU8] tU8 #[load 2 tU8 1, ret 3 (.inst 2)]] }
  ⟨name, runStart p "ab.main" args, want⟩

def abiChecks : List Check :=
  let item : AbiCall := { callee := "ab.item", params := #[some optToPlain], ret := none }
  let seven : AbiCall := { item with callee := "ab.seven" }
  let second : AbiCall := { item with callee := "ab.second", params := #[none, some optToPlain] }
  let same : AbiCall := { callee := "ab.same", params := #[none], ret := some optToPlain }
  let via (c : AbiCall) (tn : String) : AbiCall := { c with via := some tn }
  let tnOpt := "fn (?*u8) u8"
  let byte (k : Int) : Value := .optSome (.ptr ⟨some 5, k⟩)
  -- `callee(x)` for a `?*u8`.
  let direct (name callee : String) (abi : Array AbiCall) (x : Value) (want : Outcome) : Check :=
    abiProg name abi #[tOptP] #[⟨1, tU8, .call (.func callee false) #[.inst 0]⟩, ret 2 (.inst 1)] [x] want
  -- `f(x)` for a `*const fn (?*u8) u8` and a `?*u8`.
  let ptr (name : String) (abi : Array AbiCall) (b : Nat) (x : Value) (want : Outcome) (d : Dialect := llvm .v0_17_1) : Check :=
    abiProg name abi #[at' 5, tOptP] #[⟨2, tU8, .call (.inst 0) #[.inst 1]⟩, ret 3 (.inst 2)] [.ptr ⟨some b, 0⟩, x] want d
  -- `f(x).*` for a `*const fn (?*u8) *u8`, or `ab.same(x).*`.
  let res (name : String) (callee : Val) (c : AbiCall) (x : Value) (want : Outcome) : Check :=
    abiProg name #[c] #[at' 6, tOptP] #[⟨2, tPU8, .call callee #[.inst 1]⟩, load 3 tU8 2, ret 4 (.inst 3)]
      [.ptr ⟨some 3, 0⟩, x] want
  let all := #[via item tnOpt, via seven tnOpt]
  [direct "ab.direct" "ab.item" #[item] (byte 2) (.val (u8 43)),
  -- The conversion itself rejects the value, also where the callee ignores it.
  direct "ab.direct.null" "ab.seven" #[seven] .optNone (.err .illegal),
  -- Only the caller's calls of that callee, and direct ones only.
  direct "ab.direct.other" "ab.item" #[seven] (byte 2) .stuck,
  direct "ab.direct.via" "ab.item" #[via item tnOpt] (byte 2) .stuck,
  abiProg "ab.direct.second" #[second] #[tOptP] #[⟨1, tU8, .call (.func "ab.second" false) #[cU8 1, .inst 0]⟩,
    ret 2 (.inst 1)] [byte 3] (.val (u8 44)),
  ptr "ab.via" all 0 (byte 1) (.val (u8 42)), ptr "ab.via.second" all 1 (byte 1) (.val (u8 7)),
  ptr "ab.via.null" all 1 .optNone (.err .illegal),
  -- A function of the call's own type gets the values as they are.
  ptr "ab.via.own" all 2 .optNone (.val (u8 1)),
  -- A function whose pointer nothing converted to the call's type.
  ptr "ab.via.unconverted" #[via item tnOpt] 1 (byte 1) (.err .illegal),
  ptr "ab.via.direct" #[item] 0 (byte 1) (.err .illegal),
  res "ab.result" (.func "ab.same" false) same (byte 0) (.val (u8 41)),
  res "ab.result.null" (.func "ab.same" false) same .optNone (.err .illegal),
  res "ab.result.via" (.inst 0) (via same "fn (?*u8) *u8") (byte 3) (.val (u8 44)),
  res "ab.result.via.null" (.inst 0) (via same "fn (?*u8) *u8") .optNone (.err .illegal)] ++
  [("0.14.1", llvm .v0_14_1), ("0.15.2", llvm .v0_15_2), ("0.16.0", llvm .v0_16_0), ("be", be64), ("32", le32)].map
    fun (n, d) => ptr s!"ab.via.{n}" all 0 (byte 1) (.val (u8 42)) d

/-! ## Inline assembly (`Air2Lean/SemAsm.lean`, `Air2Lean/SemAsmIsa.lean`)

The blocks are those of the translator's fixtures (`examples/asm`, `asm-effects`, `asm-a64`), and small ones
whose operands do not commute. -/

/-- An operand: its constraint, its name and what it refers to (none: the block's result). -/
def opd (constraint name : String) (ref : Option Val := none) : AsmOperand := ⟨constraint, name, ref⟩

def asmI (id : InstId) (t : TyId) (source : String) (clobbers : Array String) (outs ins : Array AsmOperand) : Inst :=
  ⟨id, t, .asm source true clobbers outs ins⟩

/-- The program whose blocks are the instruction model's. -/
def isaProg : Prog := { funcs := #[], asm := .isa }

def runs (f : Func) (args : List Value) : Zig.MemM Value := exec f args isaProg

def x86 : Dialect := x86At .v0_17_1
/-- The self-hosted backend, which has the read-write memory operands. -/
def x86Self : Dialect := x86At .v0_17_1 "stage2_x86_64"
def a64 : Dialect := aarch64Debug

/-- `f(args)` on the target `d`. -/
def asmCheck (name : String) (d : Dialect) (params : Array TyId) (body : Array Inst) (args : List Value)
    (want : Outcome) : Check :=
  ⟨name, runs (withDialect d (fn params body)) args, want⟩

/-- `f(p, args)` on the x86_64 target `d`, where `p` points to the bytes `bytes`, 8-byte aligned; `ptrs` makes the pointer
parameters from it. -/
def asmMem (name : String) (bytes : List Nat) (params : Array TyId) (ptrs : Zig.Ptr → List Value) (body : Array Inst)
    (want : Outcome) (d : Dialect := x86) : Check :=
  ⟨name, do
    let p ← Zig.allocStack bytes.length 8
    for (b, i) in bytes.zipIdx do Zig.store 1 (p.elem 1 (BitVec.ofNat 64 i)) (BitVec.ofNat 8 b)
    runs (withDialect d (fn params body)) (ptrs p), want⟩

def bswap (id : InstId) (x : Val) : Inst := asmI id tU32 "bswap %[ret]" #[] #[opd "=r" "ret"] #[opd "0" "x" x]

/-- Quotient (the result, instruction 3) and remainder (through the local 2) of `%0 / %1`. -/
def divmod : Array Inst := #[⟨2, tPU32, .alloc⟩,
  asmI 3 tU32 "xorl %%edx, %%edx\n\tdivl %[b]" #[] #[opd "={eax}" "q", opd "=&{edx}" "r" (Val.inst 2)]
    #[opd "{eax}" "a" (Val.inst 0), opd "r" "b" (Val.inst 1)]]

def rdtsc (id : InstId) : Inst :=
  asmI id tU64 "rdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax" #["cc", "rdx"] #[opd "={rax}" "ret"] #[]

def mrs (reg : String) : Array Inst := #[asmI 0 tU64 s!"mrs %[ret], {reg}" #[] #[opd "=r" "ret"] #[], ret 1 (.inst 0)]

/-- A random word (the local 0) and its success flag (the local 1). -/
def rdrand : Array Inst := #[⟨0, tPU64, .alloc⟩, ⟨1, tPU8, .alloc⟩,
  asmI 2 tVoid "rdrand %[v]\n\tsetc %[ok]" #["cc"] #[opd "=r" "v" (Val.inst 0), opd "=r" "ok" (Val.inst 1)] #[]]

/-- The remainder of `%0 / %1`, with `x17` as the scratch register. -/
def rem32 (clobbers : Array String) : Array Inst := #[
  asmI 2 tU32 "udiv w17, %[n:w], w9\nmsub %[r:w], w17, w9, %[n:w]" clobbers #[opd "=r" "r"]
    #[opd "r" "n" (Val.inst 0), opd "{w9}" "d" (Val.inst 1)], ret 3 (.inst 2)]

/-- The 128-bit product of `a` and `b`: the low word at `lo`, the high one at `hi`. -/
def mulTo (id : InstId) (lo hi a b : Val) : Inst :=
  asmI id tVoid "mul %[lo], %[a], %[b]\numulh %[hi], %[a], %[b]" #[]
    #[opd "=&r" "lo" lo, opd "=r" "hi" hi] #[opd "r" "a" a, opd "r" "b" b]

/-- The 128-bit product of `%0` and `%1`: the low word through the local 2, the high one through 3. -/
def mul128 : Array Inst := #[⟨2, tPU64, .alloc⟩, ⟨3, tPU64, .alloc⟩, mulTo 4 (.inst 2) (.inst 3) (.inst 0) (.inst 1)]

/-- `W { a: u64, b: u64 }`, `*W`, `i64` and `*i64`, after the types of `fn`. -/
def asmTy (k : Nat) : TyId := types.size + k
def tW : TyId := asmTy 0

/-- A function of `%0` and `%1`, both `u64`, with a local 2 of the type `W` that holds `{ 7, 8 }`, whose fields are
at 4 and 5, and a local 6 of the type `i64`. -/
def wfn (d : Dialect) (body : Array Inst) : Func :=
  { withDialect d (fn #[tU64, tU64] (#[⟨2, asmTy 1, .alloc⟩, store 3 2 (.agg tW #[cIdx 7, cIdx 8]),
      ⟨4, tPU64, .fieldPtr (.inst 2) 0⟩, ⟨5, tPU64, .fieldPtr (.inst 2) 1⟩, ⟨6, asmTy 3, .alloc⟩] ++ body)) with
    types := types ++ #[.struct "W" "auto" #[("a", tU64), ("b", tU64)], .ptr "one" false tW, .int true 64,
      .ptr "one" false (asmTy 2)]
    layouts := layouts ++ #[{ size := some 16, align := some 8, offsets := #[0, 8] }, ptrLayout 8,
      { size := some 8, align := some 8 }, ptrLayout 8] }

/-- `%0 - %1` to the place `p`. -/
def subTo (id : InstId) (p : Val) : Inst :=
  asmI id tVoid "sub %[r], %[a], %[b]" #[] #[opd "=r" "r" p] #[opd "r" "a" (Val.inst 0), opd "r" "b" (Val.inst 1)]

/-- `f(args)` and the number of blocks after it: a local that is no register has one. -/
def asmBlocks (name : String) (f : Func) (args : List Value) (v : Value) (n : Nat) : Check :=
  ⟨name, do let v ← runs f args; pure (.ofList [v, u64 (← get).blocks.size]), .val (.ofList [v, u64 n])⟩

/-- Outputs of a block that are locals without an address, or parts of one. -/
def asmLocalChecks : List Check := [
  -- The class: an output keeps the local a register, its address as an input does not.
  inRegs "asm.out" (localFn #[asmI 4 tVoid "" #[] #[opd "=r" "x" (Val.inst 1)] #[]]) true,
  inRegs "asm.readwrite" (localFn #[asmI 4 tVoid "" #[] #[opd "+r" "x" (Val.inst 1)] #[]]) true,
  inRegs "asm.out.field" (pathFn #[asmI 8 tVoid "" #[] #[opd "=r" "x" (Val.inst 5)] #[]]) true,
  inRegs "asm.in" (localFn #[asmI 4 tU64 "" #[] #[opd "=r" "x"] #[opd "r" "p" (Val.inst 1)]]) false,
  inRegs "asm.out.in" (localFn #[asmI 4 tVoid "" #[] #[opd "=r" "x" (Val.inst 1)] #[opd "r" "p" (Val.inst 1)]]) false,
  inRegs "asm.out.inside" (localFn #[asmI 4 tVoid "" #[] #[opd "=r" "x" (Val.optSome tOpt (.inst 1))] #[]]) false,
  -- No block for it, and one for a local whose address is used elsewhere: the same value.
  asmBlocks "asm.local" (withDialect x86 (fn #[tU32, tU32] (divmod ++ #[load 4 tU32 2, ret 5 (.inst 4)])))
    [u32 17, u32 5] (u32 2) 0,
  asmBlocks "asm.local.address" (withDialect x86 (fn #[tU32, tU32] (divmod ++ #[⟨6, tU64, .bitcast false (.inst 2)⟩,
    load 4 tU32 2, ret 5 (.inst 4)]))) [u32 17, u32 5] (u32 2) 1,
  -- A field, beside one that keeps its value, and both.
  asmBlocks "asm.local.field" (wfn a64 #[subTo 7 (.inst 5), load 8 tW 2, ret 9 (.inst 8)]) [u64 9, u64 4]
    (.ofList [u64 7, u64 5]) 0,
  asmBlocks "asm.local.field.readwrite" (wfn a64 #[
    asmI 7 tVoid "sub %[x], %[x], %[v]" #[] #[opd "+r" "x" (Val.inst 5)] #[opd "r" "v" (Val.inst 1)],
    load 8 tW 2, ret 9 (.inst 8)]) [u64 9, u64 3] (.ofList [u64 7, u64 5]) 0,
  asmBlocks "asm.local.fields" (wfn a64 #[mulTo 7 (.inst 4) (.inst 5) (.inst 0) (.inst 1), load 8 tW 2,
    ret 9 (.inst 8)]) [u64 (2 ^ 63), u64 6] (.ofList [u64 0, u64 3]) 0,
  -- Two outputs at one place have no order.
  ⟨"asm.local.alias", runs (wfn a64 #[mulTo 7 (.inst 4) (.inst 4) (.inst 0) (.inst 1), ret 8 (cU8 0)])
    [u64 1, u64 1], .stuck⟩,
  -- An undefined local gets its value, at the output's own type.
  asmBlocks "asm.local.undef" (wfn a64 #[store 7 5 (.undef tU64), subTo 8 (.inst 5), load 9 tU64 5, ret 10 (.inst 9)])
    [u64 9, u64 4] (u64 5) 0,
  asmBlocks "asm.local.signed" (wfn a64 #[subTo 7 (.inst 6), load 8 (asmTy 2) 6, ret 9 (.inst 8)]) [u64 4, u64 9]
    (.int true 64 (-5)) 0,
  -- One output in memory and one in a local.
  asmMem "asm.local.memory.high" [0, 0, 0, 0, 0, 0, 0, 0] #[tPU64] (fun p => [.ptr p]) #[⟨1, tPU64, .alloc⟩,
    mulTo 2 (.inst 0) (.inst 1) (cIdx (2 ^ 63)) (cIdx 7), load 3 tU64 1, ret 4 (.inst 3)] (.val (u64 3)) a64,
  asmMem "asm.local.memory.low" [0, 0, 0, 0, 0, 0, 0, 0] #[tPU64] (fun p => [.ptr p]) #[⟨1, tPU64, .alloc⟩,
    mulTo 2 (.inst 0) (.inst 1) (cIdx (2 ^ 63)) (cIdx 7), load 3 tU64 0, ret 4 (.inst 3)] (.val (u64 (2 ^ 63))) a64,
  -- `x -= 4` three times: each turn reads what the one before wrote. The count does not depend on the block, so the
  -- loop ends whatever a mutant makes of it.
  asmBlocks "asm.local.loop" (withDialect a64 (fn #[tU64, tU64] #[⟨2, tPU64, .alloc⟩, store 3 2 (.inst 0),
    ⟨4, tPU64, .alloc⟩, store 5 4 (cIdx 0), ⟨6, tNoret, .loop #[
      asmI 7 tVoid "sub %[x], %[x], %[v]" #[] #[opd "+r" "x" (Val.inst 2)] #[opd "r" "v" (Val.inst 1)],
      load 8 tU64 4, ⟨9, tU64, .arith .add .wrap (.inst 8) (cIdx 1)⟩, store 10 4 (.inst 9),
      ⟨11, tBool, .cmp .lt (.inst 9) (cIdx 3)⟩,
      ⟨12, tNoret, .condBr (.inst 11) #[⟨13, tNoret, .«repeat» 6⟩] #[load 14 tU64 2, ret 15 (.inst 14)]⟩]⟩]))
    [u64 20, u64 4] (u64 8) 0] ++
  [(ZigVersion.v0_14_1, "0.14.1"), (.v0_15_2, "0.15.2"), (.v0_16_0, "0.16.0")].map fun (v, n) =>
    asmBlocks s!"asm.local.fields.{n}" (wfn { a64 with version := v } #[mulTo 7 (.inst 4) (.inst 5) (.inst 0) (.inst 1),
      load 8 tW 2, ret 9 (.inst 8)]) [u64 (2 ^ 63), u64 6] (.ofList [u64 0, u64 3]) 0

/-- The word behind `%0` plus one. -/
def incl : Inst := asmI 1 tVoid "incl %[x]" #["cc"] #[opd "+m" "x" (Val.inst 0)] #[]

/-- The swap of the words behind `%0` and `%1`. -/
def swapm : Inst := asmI 2 tVoid "movl %[a], %%eax\n\txchgl %%eax, %[b]\n\tmovl %%eax, %[a]" #["rax"]
  #[opd "+m" "a" (Val.inst 0), opd "+m" "b" (Val.inst 1)] #[]

/-- `rep stosb` of `n` bytes 7 at `%0`: the pointer in the local 1, the count in the local 2. -/
def fill (n : Int) : Array Inst := #[⟨1, tPMany, .alloc⟩, ⟨2, tPU64, .alloc⟩, store 3 1 (.inst 0), store 4 2 (cIdx n),
  asmI 5 tVoid "rep stosb" #["memory"] #[opd "+{rdi}" "d" (Val.inst 1), opd "+{rcx}" "c" (Val.inst 2)]
    #[opd "{al}" "b" (cU8 7)]]

/-- `rep movsb` of `n` bytes from `%1` to `%0`. -/
def copyB (n : Int) : Array Inst := #[⟨2, tPMany, .alloc⟩, ⟨3, tPMany, .alloc⟩, ⟨4, tPU64, .alloc⟩,
  store 5 2 (.inst 0), store 6 3 (.inst 1), store 7 4 (cIdx n),
  asmI 8 tVoid "rep movsb" #["memory"]
    #[opd "+{rdi}" "d" (Val.inst 2), opd "+{rsi}" "s" (Val.inst 3), opd "+{rcx}" "c" (Val.inst 4)] #[]]

/-- Item `k` of the many-pointer `%p`, as the function's value. -/
def itemAt (id p : InstId) (k : Nat) : Array Inst := #[⟨id, tU8, .ptrElemVal (.inst p) (cIdx k)⟩, ret (id + 1) (.inst id)]

def fillMem (name : String) (n : Int) (rest : Array Inst) (want : Outcome) : Check :=
  asmMem name [10, 20, 30, 40] #[tMany] (fun p => [.ptr p]) (fill n ++ rest) want

/-- `copyB` to the first of the four bytes from item `s`, then item `k`. -/
def copyMem (name : String) (n : Int) (s k : Nat) (want : Outcome) : Check :=
  asmMem name [10, 20, 30, 40] #[tMany, tMany] (fun p => [.ptr p, .ptr (p.elem 1 (BitVec.ofNat 64 s))])
    (copyB n ++ itemAt 9 0 k) want

def asmChecks : List Check := [
  asmCheck "asm.reg" x86 #[tU32] #[bswap 1 (.inst 0), ret 2 (.inst 1)] [u32 0x12345678] (.val (u32 0x78563412)),
  -- The result and an output behind a pointer; the divisor zero faults.
  asmCheck "asm.outputs.result" x86 #[tU32, tU32] (divmod ++ #[ret 4 (.inst 3)]) [u32 17, u32 5] (.val (u32 3)),
  asmCheck "asm.outputs.stored" x86 #[tU32, tU32] (divmod ++ #[load 4 tU32 2, ret 5 (.inst 4)]) [u32 17, u32 5]
    (.val (u32 2)),
  asmCheck "asm.fault" x86 #[tU32, tU32] (divmod ++ #[ret 4 (.inst 3)]) [u32 17, u32 0] (.err .trap),
  -- Operands that do not commute, and a read-write one after the input in the block's parameters.
  asmCheck "asm.a64.order" a64 #[tU64, tU64] #[asmI 2 tU64 "sub %[r], %[a], %[b]" #[] #[opd "=r" "r"]
    #[opd "r" "a" (Val.inst 0), opd "r" "b" (Val.inst 1)], ret 3 (.inst 2)] [u64 9, u64 4] (.val (u64 5)),
  asmCheck "asm.a64.readwrite" a64 #[tU64, tU64] #[⟨2, tPU64, .alloc⟩, store 3 2 (.inst 0),
    asmI 4 tVoid "sub %[x], %[x], %[v]" #[] #[opd "+r" "x" (Val.inst 2)] #[opd "r" "v" (Val.inst 1)],
    load 5 tU64 2, ret 6 (.inst 5)] [u64 10, u64 4] (.val (u64 6)),
  asmCheck "asm.readwrite" x86 #[tU64, tU64] #[⟨2, tPU64, .alloc⟩, store 3 2 (.inst 0),
    asmI 4 tVoid "addq %[v], %[x]" #["cc"] #[opd "+r" "x" (Val.inst 2)] #[opd "r" "v" (Val.inst 1)],
    load 5 tU64 2, ret 6 (.inst 5)] [u64 10, u64 5] (.val (u64 15)),
  -- A read-write output that has no value yet.
  asmCheck "asm.readwrite.undefined" x86 #[tU64] #[⟨2, tPU64, .alloc⟩,
    asmI 4 tVoid "addq %[v], %[x]" #["cc"] #[opd "+r" "x" (Val.inst 2)] #[opd "r" "v" (Val.inst 0)],
    ret 6 (cU8 0)] [u64 5] (.err .unspecified),
  -- `2^63 * 6 = 3 * 2^64`: two outputs in their order.
  asmCheck "asm.a64.outputs.low" a64 #[tU64, tU64] (mul128 ++ #[load 5 tU64 2, ret 6 (.inst 5)]) [u64 (2 ^ 63), u64 6]
    (.val (u64 0)),
  asmCheck "asm.a64.outputs.high" a64 #[tU64, tU64] (mul128 ++ #[load 5 tU64 3, ret 6 (.inst 5)]) [u64 (2 ^ 63), u64 6]
    (.val (u64 3)),
  -- A written register that is no clobber: the translator refuses the block, and it is stuck.
  asmCheck "asm.a64.clobber" a64 #[tU32, tU32] (rem32 #["x17"]) [u32 17, u32 5] (.val (u32 2)),
  asmCheck "asm.a64.clobber.missing" a64 #[tU32, tU32] (rem32 #[]) [u32 17, u32 5] .stuck,
  -- Memory operands: read and written, written, read, and two at once.
  asmMem "asm.mem.readwrite" [255, 1, 0, 0] #[tPU32] (fun p => [.ptr p]) #[
    incl, load 2 tU32 0, ret 3 (.inst 2)] (.val (u32 512)) x86Self,
  -- No probe shows that the LLVM backend assembles it as the model's instruction.
  asmMem "asm.backend" [255, 1, 0, 0] #[tPU32] (fun p => [.ptr p]) #[incl, ret 2 (cU8 0)] .stuck,
  asmMem "asm.mem.output" [0, 0, 0, 0, 0, 0, 0, 0] #[tPU64] (fun p => [.ptr p]) #[
    asmI 1 tVoid "movq %[v], %[x]" #[] #[opd "=m" "x" (Val.inst 0)] #[opd "r" "v" (cIdx 77)], load 2 tU64 0,
    ret 3 (.inst 2)] (.val (u64 77)),
  asmCheck "asm.mem.input" x86 #[tU64] #[asmI 1 tU64 "movq %[x], %[ret]" #[] #[opd "=r" "ret"]
    #[opd "m" "x" (Val.inst 0)], ret 2 (.inst 1)] [u64 88] (.val (u64 88)),
  asmMem "asm.mem.swap.first" [1, 0, 0, 0, 2, 0, 0, 0] #[tPU32, tPU32] (fun p => [.ptr p, .ptr (p.elem 4 1)])
    #[swapm, load 3 tU32 0, ret 4 (.inst 3)] (.val (u32 2)) x86Self,
  asmMem "asm.mem.swap.second" [1, 0, 0, 0, 2, 0, 0, 0] #[tPU32, tPU32] (fun p => [.ptr p, .ptr (p.elem 4 1)])
    #[swapm, load 3 tU32 1, ret 4 (.inst 3)] (.val (u32 1)) x86Self,
  -- Two outputs at one place: the order of the two stores is not the block's contract.
  asmMem "asm.mem.alias" [1, 0, 0, 0, 2, 0, 0, 0] #[tPU32, tPU32] (fun p => [.ptr p, .ptr p])
    #[swapm, ret 4 (cU8 0)] (.err .unspecified) x86Self,
  -- Regions: the bytes written and not written, the pointer moved, the count.
  fillMem "asm.region.write" 3 (itemAt 6 0 2) (.val (u8 7)),
  fillMem "asm.region.write.end" 3 (itemAt 6 0 3) (.val (u8 40)),
  fillMem "asm.region.pointer" 3 (#[load 6 tMany 1] ++ itemAt 7 6 0) (.val (u8 40)),
  fillMem "asm.region.count" 3 #[load 6 tU64 2, ret 7 (.inst 6)] (.val (u64 0)),
  fillMem "asm.region.empty" 0 (itemAt 6 0 0) (.val (u8 10)),
  fillMem "asm.region.outside" 5 #[ret 6 (cU8 0)] (.err .illegal),
  copyMem "asm.region.read" 2 2 1 (.val (u8 40)),
  copyMem "asm.region.overlap" 2 1 0 (.err .unspecified),
  -- Environment reads: a word per output, in output order, cut to the output's width.
  ⟨"asm.env", withWords #[9, 4] (runs (withDialect x86 (fn #[] #[rdtsc 0, rdtsc 1,
    ⟨2, tU64, .arith .sub .wrap (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)])) []), .val (u64 5)⟩,
  ⟨"asm.env.first", withWords #[0x109, 0x204] (runs (withDialect x86 (fn #[]
    (rdrand ++ #[load 3 tU64 0, ret 4 (.inst 3)]))) []), .val (u64 0x109)⟩,
  ⟨"asm.env.second", withWords #[0x109, 0x204] (runs (withDialect x86 (fn #[]
    (rdrand ++ #[load 3 tU8 1, ret 4 (.inst 3)]))) []), .val (u8 4)⟩,
  ⟨"asm.env.a64", withWords #[6] (runs (withDialect a64 (fn #[] (mrs "ctr_el0"))) []), .val (u64 6)⟩,
  -- macOS stops a program that reads this register.
  ⟨"asm.env.a64.os", withWords #[6] (runs (withDialect aarch64 (fn #[] (mrs "ctr_el0"))) []), .stuck⟩,
  -- No meaning: a spin hint in a sequential body (`spinChecks` has the others), a block outside the allowlist, an
  -- operand that is no integer, a program without functions of its blocks.
  asmCheck "asm.spin" x86 #[] #[asmI 0 tVoid "pause" #[] #[] #[], ret 1 (cU8 0)] [] .stuck,
  asmCheck "asm.unlisted" x86 #[] #[asmI 0 tVoid "hlt" #[] #[] #[], ret 1 (cU8 0)] [] .stuck,
  asmCheck "asm.operand" x86 #[tBool] #[bswap 1 (.inst 0), ret 2 (.inst 1)] [.bool true] .stuck,
  ⟨"asm.program", exec (withDialect x86 (fn #[tU32] #[bswap 1 (.inst 0), ret 2 (.inst 1)])) [u32 1], .stuck⟩,
  -- Lane 0 of a vector is the lowest part of its register.
  ⟨"asm.vector.bits", StateT.lift (do
    pure (.int false 128 (← (asmOps (fn #[] #[])).bits tV4U32 (.ofList [u32 1, u32 2, u32 3, u32 4])))),
    .val (.int false 128 0x00000004000000030000000200000001)⟩,
  -- An integer of 128 bits is no value of one register.
  ⟨"asm.wide", StateT.lift (do
    pure (.int false 128 (← (asmOps (rcun rcU128 tArrP)).bits rcU128 (.int false 128 1)))), .stuck⟩,
  ⟨"asm.vector.value", StateT.lift ((asmOps (fn #[] #[])).ofBits tV4U32 0x00000004000000030000000200000001),
    .val (.ofList [u32 1, u32 2, u32 3, u32 4])⟩] ++
  [(ZigVersion.v0_14_1, "0.14.1"), (.v0_15_2, "0.15.2"), (.v0_16_0, "0.16.0")].flatMap fun (v, n) => [
    asmCheck s!"asm.reg.{n}" (x86At v) #[tU32] #[bswap 1 (.inst 0), ret 2 (.inst 1)] [u32 0x12345678]
      (.val (u32 0x78563412)),
    asmCheck s!"asm.a64.outputs.high.{n}" { a64 with version := v } #[tU64, tU64]
      (mul128 ++ #[load 5 tU64 3, ret 6 (.inst 5)]) [u64 (2 ^ 63), u64 6] (.val (u64 3))]

/-- The interpreter's stop at a spin hint is the one that the generated code calls. -/
theorem spinHint_generated {Tgt σ : Type} : (Zig.spinLoopHintC : Zig.CM Tgt σ Unit) = Zig.yieldC := rfl

/-- `std.atomic.spinLoopHint()` by the instruction `source`. -/
def spinI (source : String) (id : InstId := 12) : Inst := asmI id tVoid source #[] #[] #[]

/-- A spin hint in a concurrent function, over every schedule. -/
def spinChecks : List Whole := [
  { name := "asm.spin.runs", d := x86, main := #[spinI "pause", ret 13 (cU8 3)], want := [.val (u8 3)] },
  { name := "asm.spin.a64", d := a64, main := #[spinI "isb", ret 13 (cU8 3)], want := [.val (u8 3)] },
  -- It orders nothing: the child's store comes before or after the load.
  { name := "asm.spin.order", d := x86, child := childStore ++ childRet, want := [.val (u32 0), .val (u32 7)],
    main := spawnI ++ #[spinI "pause", ⟨13, tU32, .atomicLoad (.inst 0) .acquire⟩, joinI 14, ret 15 (.inst 13)] },
  -- The other architecture's instruction is outside the allowlist.
  { name := "asm.spin.arch", d := x86, main := #[spinI "isb", ret 13 (cU8 3)], want := [.stuck] }]

/-- Another thread can run at a spin hint: the body stops there, before its return. -/
def spinStops : Bool :=
  let f := withDialect x86 (fn #[] #[spinI "pause" 0, ret 1 (cU8 0)])
  letI : SpawnTargets ST := childTargets .available
  match execFunc (M := Zig.ConcM ST) { funcs := #[] } (fun _ _ => Zig.ConcM.liftMem (StateT.lift Sem.stuck)) f [] 1 {} with
  | .sync .yield _ _ => true
  | _ => false

def checks : List Check :=
  modelChecks ++ oracleChecks ++ osChecks ++ fnChecks ++ abiArmChecks ++ abiChecks ++ targetInitChecks ++ nanChecks ++ targetChecks ++ arithChecks ++ divChecks ++ bitChecks ++ cmpChecks ++ castChecks ++ optChecks ++ constChecks ++
  memChecks ++ copyChecks ++ copyLenChecks ++ valueChecks ++ undefFieldChecks ++ aggChecks ++ retLoadChecks ++ paddedChecks ++ enumChecks ++ flowChecks ++ callChecks ++
  addrChecks ++ floatChecks ++ bulkChecks ++ packedChecks ++ optPtrChecks ++ errMemChecks ++ vecChecks ++ intBitChecks ++ globalChecks ++
  unionChecks ++ rawUnionChecks ++ bitsChecks ++ ptrCastChecks ++ nameChecks ++ laneChecks ++ lanePlaceChecks ++ addressChecks ++ runtimeLaneChecks ++ optSliceChecks ++ nullChecks ++ atomicChecks ++ handleChecks ++
  carriedChecks ++ passChecks ++ undefPtrChecks ++ reprChecks ++ fieldChecks ++ asmChecks ++ asmLocalChecks

/-- `Sem.panicOf?` classifies every member of `debug.FullPanic(defaultPanic)` that
the translator admits (`panicErrorFor?`) as the translator does, so a function `Check` accepts
never calls a handler the certificate cannot state. Checked by `main` (`panicErrorFor?` splits
strings, which the kernel does not reduce). -/
def panicTablesAgree : Bool := ["integerOverflow", "integerOutOfBounds", "integerPartOutOfBounds", "shlOverflow",
    "shrOverflow", "shiftRhsTooBig", "castTruncatedData", "negativeToUnsigned", "outOfBounds",
    "startGreaterThanEnd", "divideByZero", "reachedUnreachable", "exactDivisionRemainder",
    "unwrapNull", "unwrapError", "forLenMismatch", "invalidEnumValue", "corruptSwitch", "call",
    "sentinelMismatch", "copyLenMismatch", "memcpyLenMismatch", "memcpyAlias", "castToNull",
    "incorrectAlignment", "sliceCastLenRemainder", "unexpectedErrorCode", "loadUninstantiableType",
    "invalidErrorCode", "inactiveUnionField", "inactiveUnionField__anon_0123456789ab", "sentinelMismatch__anon_7"].all (fun m =>
      let name := "debug.FullPanic((function 'defaultPanic'))." ++ m
      (panicOf? name).map (fun e => match e with
        | .overflow => ".overflow" | .outOfBounds => ".outOfBounds" | .divByZero => ".divByZero"
        | .unreachable => ".unreachable" | .panic => ".panic" | _ => "") == panicErrorFor? name &&
        (panicOf? name).isSome) &&
  -- No handler: an unknown member, and a name inside an instance or without its number.
  ["unknownMember", "unknownMember__anon_7", "integerOverflow__anon_7", "sentinelMismatch__anon_7.inner", "sentinelMismatch__anon_"].all (fun m =>
      let name := "debug.FullPanic((function 'defaultPanic'))." ++ m
      panicOf? name == none && panicErrorFor? name == none)

end SemArms

def main (args : List String) : IO Unit := do
  if args == ["--native"] then
    SemArms.nativeRows.forM (IO.println ·)
    return
  let results := SemArms.checks.map fun check =>
    (check.name, decide (SemArms.outcome check.run = check.want))
  let results := results ++
    (SemArms.boundChecks ++ SemArms.osBoundChecks ++ SemArms.spinChecks).map (fun check => (check.name, check.passes)) ++
    SemArms.libmChecks ++ [("model.stop", SemArms.modelStops), ("asm.spin.stop", SemArms.spinStops),
      ("panic.tables.agree", SemArms.panicTablesAgree)]
  let mut failed := 0
  for (name, passed) in results do
    if passed then IO.println s!"check ok {name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {name}"
  IO.println s!"checks: {results.length}, failed: {failed}"
  if failed != 0 then throw (IO.userError s!"{failed} interpreter-arm checks failed")
