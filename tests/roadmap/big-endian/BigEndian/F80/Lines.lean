import BigEndian.Lines

/-! T03: the lines of `f80_native.zig` from one translation of `f80.zig`, in its format (one line
per case). `BigEndian.F80.<V>.Diff` gives the translation of each Zig version `V` and target;
`check.sh` compares each with `observed/f80-<version>-<arch>-linux.txt`, the native output. -/

open Zig BigEndian.Lines

namespace BigEndian.F80.Lines

/-- The translated functions of one export of `f80.zig`. -/
structure Impl where
  mem0 : Mem
  f80Bytes : F80 → MemM (Vector (BitVec 8) 10)
  f80FromBytes : Vector (BitVec 8) 10 → MemM (BitVec 80)
  f80OfBits : BitVec 80 → Result F80
  negBits : BitVec 80 → Result (BitVec 80)
  absBits : BitVec 80 → Result (BitVec 80)
  arrayItem : BitVec 80 → MemM (BitVec 80)
  structField : BitVec 8 → BitVec 80 → MemM (BitVec 80)
  optional : BitVec 80 → Bool → MemM (BitVec 80)
  nanStore : MemM (Vector (BitVec 8) 10)
  nanGlobal : MemM (Vector (BitVec 8) 10)
  nanField : MemM (Vector (BitVec 8) 10)
  nanMemset : MemM (Vector (BitVec 8) 10)

/-- An `f80` prints as its bits (`f80_native.zig` bit-casts it to a `u80`). -/
instance : Out F80 := ⟨fun v => Out.str v.bits⟩

/-- The cases of `f80_native.zig`, in its order. -/
def lines (f : Impl) : List String := Id.run do
  let run {α : Type} (x : MemM α) : Result α := runMem f.mem0 x
  let mut out : Array String := #[]
  for x in [0x3fff8000000000000001, 0xc063a1b2c3d4e5f60718, 0x40018000000000000000, 2 ^ 79, 1] do
    let v := BitVec.ofNat 80 x
    out := out.push (line "f80Bytes" [toString x] (run (f.f80Bytes ⟨v⟩)))
    out := out.push (line "f80OfBits" [toString x] (f.f80OfBits v))
    out := out.push (line "negBits" [toString x] (f.negBits v))
    out := out.push (line "absBits" [toString x] (f.absBits v))
    out := out.push (line "arrayItem" [toString x] (run (f.arrayItem v)))
    out := out.push (line "structField" ["7", toString x] (run (f.structField 7 v)))
    out := out.push (line "optional" [toString x, "1"] (run (f.optional v true)))
    out := out.push (line "optional" [toString x, "0"] (run (f.optional v false)))
  for b in [[0xc0, 0x63, 0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18],
      [0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x40, 0x09],
      [0x80, 0, 0, 0, 0, 0, 0, 0x80, 0x3f, 0xff]] do
    let v : Vector (BitVec 8) 10 := Vector.ofFn fun i => BitVec.ofNat 8 (b.getD i 0)
    out := out.push (line "f80FromBytes" (b.map toString) (run (f.f80FromBytes v)))
  out := out.push (line "nanStore" [] (run f.nanStore))
  out := out.push (line "nanGlobal" [] (run f.nanGlobal))
  out := out.push (line "nanField" [] (run f.nanField))
  out := out.push (line "nanMemset" [] (run f.nanMemset))
  return out.toList

/-- Print the lines of one translation. -/
def print (f : Impl) : IO Unit := do
  for l in lines f do IO.println l

end BigEndian.F80.Lines
