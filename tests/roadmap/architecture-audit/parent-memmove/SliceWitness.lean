/-! Appended by `check.sh` to the 0.17.1 translation of
`tests/roadmap/illegal-behavior/slicelen.zig` (namespace `SliceLen`), after
`abbrev auditFixed : Bool := …`: `true` for the translation, `false` for it with the slice end
fact's check removed, the model before the fix (`illegal-behavior/mutations.py
slice-end-fact-unchecked`). Kernel checks (`decide +kernel`) of finding 4 of
docs/architecture-audit/2026-12-17-parent-union-memmove-len.md, on a 4-byte block `p`: with
runtime safety off, `s[0..2]` of the one-item slice at `p` is illegal behaviour (slicing past the
operand's length). -/

open Zig SliceLen

/-- `read` on a fresh 4-byte block whose second byte is 9. -/
def auditOn (read : Ptr → MemM (BitVec 8)) : Option (Except Error (BitVec 8)) :=
  ((do let p ← alloc .heap 4 8; store 1 (p.add 1) (9 : BitVec 8); read p).run' (mem0 .fresh)).run

/-- Finding 4: a value (the byte past the slice) before the fix, `.illegal` after it. -/
theorem audit_readPrefix_short :
    auditOn (fun p => readPrefix ⟨p, 1⟩) =
      if auditFixed then some (.error .illegal) else some (.ok 9) := by decide +kernel

/-- A slice of two items: the byte, either way. -/
theorem audit_readPrefix_two : auditOn (fun p => readPrefix ⟨p, 2⟩) = some (.ok 9) := by
  decide +kernel
