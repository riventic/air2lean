/-! Appended by `check.sh` to the 0.17.1 translation of
`tests/roadmap/illegal-behavior/movelen.zig` (namespace `MoveLen`), after
`abbrev auditFixed : Bool := …`: `true` for the translation, `false` for it with every length
check removed (the emitter's and the `copy_len` fact's), the model before the fixes
(`illegal-behavior/mutations.py memmove-length-unchecked`). Kernel checks (`decide +kernel`) of
candidates 2 and 3 of docs/architecture-audit/2026-12-17-parent-union-memmove-len.md, on a
4-byte block `p`:
`@memmove` with runtime safety off of the one byte at `p` to the two at `p + 2` is illegal
behaviour (langref `@memmove`: two lengths must be equal). -/

open Zig MoveLen

/-- `move` on a fresh 4-byte block. -/
def auditOn (move : Ptr → MemM Unit) : Option (Except Error Unit) :=
  ((do let p ← alloc .heap 4 8; move p).run' (mem0 .fresh)).run

/-- Candidate 2, two slices: a value before the fix, `.illegal` after it. -/
theorem audit_moveSlices_unequal :
    auditOn (fun p => moveSlices ⟨p.add 2, 2⟩ ⟨p, 1⟩) =
      if auditFixed then some (.error .illegal) else some (.ok ()) := by decide +kernel

/-- Candidate 3, one comptime-known length (2): a value before the fix, `.illegal` after it. -/
theorem audit_moveToArray_unequal :
    auditOn (fun p => moveToArray (p.add 2) ⟨p, 1⟩) =
      if auditFixed then some (.error .illegal) else some (.ok ()) := by decide +kernel
theorem audit_moveFromArray_unequal :
    auditOn (fun p => moveFromArray ⟨p.add 2, 1⟩ p) =
      if auditFixed then some (.error .illegal) else some (.ok ()) := by decide +kernel
