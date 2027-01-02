import Global.Gen

/-! Three placements of the constants, built from the blocks `m` of a start memory (check.sh puts the imports and
tests/roadmap/global-init/Rows.lean before this text, and a `main` after it). -/

/-- One byte for a linker: equal, or both a byte of a pointer (to two constants that may be one). Not every pair that
the model lets overlap (`Zig.Byte.mayAgree`): a byte of a pointer may agree with any, and constants that differ would
all be proposed on the first pointer. -/
def like : Zig.Byte → Zig.Byte → Bool
  | .ptrFrag _ i, .ptrFrag _ j => i == j
  | x, y => x == y

/-- Each block on the longest one (the first of these) whose last bytes are its own, as LLVM and the linker merge
constants; a writable block, and one without another such one, at an address of its own. It proposes a writable
block's address for a constant too, which the model must refuse. -/
def merged (m : Zig.Mem) : Zig.Placement :=
  { propose := fun k => do
      let b ← m.blocks[k]?
      let fits (c : Zig.Block) := b.bytes.size ≤ c.bytes.size &&
        (List.range b.bytes.size).all fun i =>
          like (b.bytes.getD i .undef) (c.bytes.getD (c.bytes.size - b.bytes.size + i) .undef)
      let size (j : Nat) := (m.blocks[j]?).elim 0 (·.bytes.size)
      let homes := (List.range m.blocks.size).filter fun j => (m.blocks[j]?).any fits
      let homes := if b.kind = .constGlobal then homes else [k]
      let j := homes.foldl (fun i j => if size i < size j then j else i) k
      let j := (homes.find? (size · == size j)).getD k
      some (65536 + 4096 * j + (size j - b.bytes.size)) }

/-- One address for every block: only blocks that may be one object take it. -/
def single : Zig.Placement := { propose := fun _ => some 65536 }

/-- No block overlaps another; each on the constants that it agrees with; all at one address. -/
def placements (m : Zig.Mem) : List Zig.Placement := [.fresh, merged m, single]
