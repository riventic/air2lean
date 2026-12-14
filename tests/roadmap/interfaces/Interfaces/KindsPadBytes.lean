import Air2Lean.Air.Dialect
import ZigLean.Endian

/-!
# The model's bytes of the padded sentinel buffers (M04, `interfaces/check.sh`)

`lean --run Interfaces/KindsPadBytes.lean VERSION` prints the lines of `native/padded.zig` as the
model has them: the bytes of each sentinel and appended item that `Interfaces/KindsPadExtSpec.lean`
(the padding stored extended, `Zig.intEncExt`) or `Interfaces/KindsPadLooseSpec.lean` (the padding
undefined, `Zig.intEncOf`) states, by the version's rule (`ZigVersion.intPaddingExtended`, what
the translator uses for an LLVM build). A bit the model leaves undefined is `?`; `check.sh`
compares the lines with the native outputs `expected/VERSION-x86_64-linux.txt`, `?` matching
either bit.
-/

open Zig

/-- A byte's 8 bits, most significant first; `?` for an undefined bit. -/
def showByte (b : Byte) : String :=
  match b.defBits with
  | some (d, x) => String.ofList ((List.range 8).reverse.map fun i =>
      if d.getLsbD i then (if x.getLsbD i then '1' else '0') else '?')
  | none => "pointer"

/-- The line of one item: its bytes under the version's encoding. -/
def line (extended signed : Bool) (name : String) {n : Nat} (v : BitVec n) : String :=
  let bs := if extended then (intEncExt .little signed n).encode v else (intEncOf .little n).encode v
  s!"{name}:" ++ String.join (bs.toList.map (" " ++ showByte ·))

/-- The lines of one kind: the sentinel `z` and the appended item `c`, as `padded.zig` prints
them. -/
def kind (extended signed : Bool) (label : String) {n : Nat} (z c : BitVec n) : List String :=
  [line extended signed s!"{label} make sentinel" z, line extended signed s!"{label} append item" c,
   line extended signed s!"{label} append sentinel" z, line extended signed s!"{label} resize sentinel" z]

def main (args : List String) : IO UInt32 := do
  let some v := (args.head?.bind Air2Lean.ZigVersion.ofString?) | do
    IO.eprintln "usage: KindsPadBytes.lean VERSION"; return 2
  let ext := v.intPaddingExtended
  for l in kind ext false "u7" (127 : BitVec 7) 0x15 ++ kind ext false "u24" (0xffffff : BitVec 24) 0x123456 ++
      kind ext true "i48" (-1 : BitVec 48) 0x123456789a do
    IO.println l
  return 0
