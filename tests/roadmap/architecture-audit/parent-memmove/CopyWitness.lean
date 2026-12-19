/-! Appended by `check.sh` to the 0.17.1 translation of
`tests/roadmap/illegal-behavior/copylen.zig` (namespace `CopyLen`), after
`abbrev auditFixed : Bool := …`: `true` for the translation, `false` for it with the copy length
fact's check removed, the model before the fix (`illegal-behavior/mutations.py
copy-length-unchecked`). Kernel checks (`decide +kernel`) of candidate 3 of
docs/architecture-audit/2026-12-17-parent-union-memmove-len.md for `@memcpy`, on a 4-byte block
`p`: with runtime safety off, a copy of the one byte at `p` to the two at `p + 2` is illegal
behaviour (langref `@memcpy`: two lengths must be equal). -/

open Zig CopyLen

/-- `copy` on a fresh 4-byte block. -/
def auditOn (copy : Ptr → MemM Unit) : Option (Except Error Unit) :=
  ((do let p ← alloc .heap 4 8; copy p).run' (mem0 .fresh)).run

/-- The outcome before the fix (a value) and after it (`.illegal`). -/
def auditWant : Option (Except Error Unit) :=
  if auditFixed then some (.error .illegal) else some (.ok ())

/-- Candidate 3, one comptime-known length (2), with runtime safety off. -/
theorem audit_copyToArray_unequal :
    auditOn (fun p => copyToArray (p.add 2) ⟨p, 1⟩) = auditWant := by decide +kernel
theorem audit_copyFromArray_unequal :
    auditOn (fun p => copyFromArray ⟨p.add 2, 1⟩ p) = auditWant := by decide +kernel

/-- Equal lengths and the legal `s[0..2]` copy (no fact involved): a value either way. -/
theorem audit_copyToArray_equal :
    auditOn (fun p => copyToArray (p.add 2) ⟨p, 2⟩) = some (.ok ()) := by decide +kernel
theorem audit_copyPrefix_longer :
    auditOn (fun p => copyPrefix (p.add 2) ⟨p, 4⟩) = some (.ok ()) := by decide +kernel

/-- Two slices: `Zig.memcpy` checks the source's length too (row 25, fixed before). -/
theorem audit_copySlices_unequal :
    auditOn (fun p => copySlices ⟨p.add 2, 2⟩ ⟨p, 1⟩) = some (.error .illegal) := by decide +kernel

/-- Runtime safety on: Sema's `copyLenMismatch` check panics first. -/
theorem audit_copyToArraySafe_unequal :
    auditOn (fun p => copyToArraySafe (p.add 2) ⟨p, 1⟩) = some (.error .panic) := by decide +kernel
