import Global.Gen

/-! Three placements of the constants, built from the blocks `m` of a start memory (check.sh puts the imports and
tests/roadmap/global-init/Rows.lean before this text, and a `main` after it). -/

/-- Each block on the first one whose last bytes may be its own, as LLVM and the linker merge constants; a block
without such a one at an address of its own. It proposes a writable block's address too, which the model must refuse. -/
def merged (m : Zig.Mem) : Zig.Placement :=
  { propose := fun k => do
      let b ← m.blocks[k]?
      let fits (c : Zig.Block) := b.bytes.size ≤ c.bytes.size &&
        (List.range b.bytes.size).all fun i =>
          (b.bytes.getD i .undef).mayAgree (c.bytes.getD (c.bytes.size - b.bytes.size + i) .undef)
      let j ← (List.range (k + 1)).find? fun j => (m.blocks[j]?).any fits
      some (65536 + 4096 * j + ((← m.blocks[j]?).bytes.size - b.bytes.size)) }

/-- One address for every block: only blocks that may be one object take it. -/
def single : Zig.Placement := { propose := fun _ => some 65536 }

/-- No block overlaps another; each on the constants that it agrees with; all at one address. -/
def placements (m : Zig.Mem) : List Zig.Placement := [.fresh, merged m, single]
