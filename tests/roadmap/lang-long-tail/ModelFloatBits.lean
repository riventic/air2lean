import LangLongTail.FloatBits

/-! The translated `float_bits.zig` against `probe_float_bits.zig`'s native output.

    lake env lean --run tests/roadmap/lang-long-tail/ModelFloatBits.lean <native output>

(with the compiled `LangLongTail.FloatBits` of a version on `LEAN_PATH`, as `check.sh` does)
prints the probe's lines from the translation: for each float width, a float's bits
(`Zig.Float.toBits?`, `BitVec fmt.width`) under integer operators against a literal-width
integer, and integers' bits as floats (`Zig.Float.ofBits`) under float operators and `<`. Zig
leaves a NaN's bits open: the bits of a NaN operand are `.unspecified` in the model (the probe
prints `unspecified` for them), and a NaN result prints as `nan`, never its bits. It fails
unless the native file has exactly these lines. -/

open FloatBits Zig

def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The probe's lines of one width: its operands (`values`, as bits) and integers `xs`. -/
def widthLines (fmt : FloatFmt) (name : String) (values xs : List Nat)
    (intOps : BitVec fmt.width → Zig.Float fmt → Result (BitVec fmt.width))
    (floatOps : BitVec fmt.width → BitVec fmt.width → Result (Zig.Float fmt))
    (floatLess : BitVec fmt.width → BitVec fmt.width → Result Bool) : List String :=
  let bv (n : Nat) : BitVec fmt.width := BitVec.ofNat fmt.width n
  let ints := values.flatMap fun f => xs.map fun x =>
    let r := match (intOps (bv x) (Zig.Float.ofBits (bv f))).run with
      | some (.ok v) => hexNat v.toNat
      | some (.error .unspecified) => "unspecified"
      | _ => "model-error"
    s!"intOps{name} {hexNat x} {hexNat f} {r}"
  let floats := values.flatMap fun x => values.flatMap fun y =>
    let r := match (floatOps (bv x) (bv y)).run with
      | some (.ok v) => if v.isNaN then "nan" else hexNat v.bits.toNat
      | _ => "model-error"
    let l := match (floatLess (bv x) (bv y)).run with
      | some (.ok b) => if b then "1" else "0"
      | _ => "model-error"
    [s!"floatOps{name} {hexNat x} {hexNat y} {r}", s!"floatLess{name} {hexNat x} {hexNat y} {l}"]
  ints ++ floats

/-- The integers of the probe: zero, all ones, and spread bits (`0x9e37…c835` truncated). -/
def xsOf (n : Nat) : List Nat :=
  [0, 2 ^ n - 1, 0x9e3779b97f4a7c15_f39cc0605cedc835 % 2 ^ n]

def modelLines : List String :=
  widthLines .f16 "F16"
    [0, 0x8000, 0x3c00, 0xc100, 0x3555, 1, 0x400, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7e00]
    (xsOf 16) intOpsF16 floatOpsF16 floatLessF16 ++
  widthLines .f32 "F32"
    [0, 0x80000000, 0x3f800000, 0xc0200000, 0x3eaaaaab, 1, 0x800000, 0x7f7fffff, 0xff7fffff,
      0x7f800000, 0xff800000, 0x7fc00000]
    (xsOf 32) intOpsF32 floatOpsF32 floatLessF32 ++
  widthLines .f64 "F64"
    [0, 0x8000000000000000, 0x3ff0000000000000, 0xc004000000000000, 0x3fd5555555555555, 1,
      0x10000000000000, 0x7fefffffffffffff, 0xffefffffffffffff, 0x7ff0000000000000,
      0xfff0000000000000, 0x7ff8000000000000]
    (xsOf 64) intOpsF64 floatOpsF64 floatLessF64 ++
  widthLines .f80 "F80"
    [0, 0x80000000000000000000, 0x3fff8000000000000000, 0xc000a000000000000000,
      0x3ffdaaaaaaaaaaaaaaab, 1, 0x18000000000000000, 0x7ffeffffffffffffffff,
      0xfffeffffffffffffffff, 0x7fff8000000000000000, 0xffff8000000000000000,
      0x7fffc000000000000000]
    (xsOf 80) intOpsF80 floatOpsF80 floatLessF80 ++
  widthLines .f128 "F128"
    [0, 0x80000000000000000000000000000000, 0x3fff0000000000000000000000000000,
      0xc0004000000000000000000000000000, 0x3ffd5555555555555555555555555555, 1,
      0x10000000000000000000000000000, 0x7ffeffffffffffffffffffffffffffff,
      0xfffeffffffffffffffffffffffffffff, 0x7fff0000000000000000000000000000,
      0xffff0000000000000000000000000000, 0x7fff8000000000000000000000000000]
    (xsOf 128) intOpsF128 floatOpsF128 floatLessF128

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: ModelFloatBits.lean <native output>"; return 2
  let native := (← IO.FS.lines path).toList.filter (· ≠ "")
  if native == modelLines then
    IO.println s!"float_bits: {modelLines.length} native lines match the model"
    return 0
  IO.eprintln "float_bits: the native output differs from the model"
  for (m, n) in modelLines.zip native do
    if m != n then IO.eprintln s!"  model:  {m}\n  native: {n}"
  if modelLines.length != native.length then
    IO.eprintln s!"  {modelLines.length} model lines, {native.length} native lines"
  return 1
