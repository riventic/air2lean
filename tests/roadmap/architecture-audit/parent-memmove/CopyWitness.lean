/-! Appended by `check.sh` to the 0.17.1 translation of
`tests/roadmap/illegal-behavior/copylen.zig` (namespace `CopyLen`). Kernel checks
(`decide +kernel`) of candidate 3 of docs/architecture-audit/2026-12-17-parent-union-memmove-len.md
for `@memcpy`, on a 4-byte block `p`: with runtime safety off, a copy of the one byte at `p` to
the two at `p + 2` is illegal behaviour (langref `@memcpy`: two lengths must be equal). -/

open Zig CopyLen

/-- `copy` on a fresh 4-byte block. -/
def auditOn (copy : Ptr → MemM Unit) : Option (Except Error Unit) :=
  ((do let p ← alloc .heap 4 8; copy p).run' (mem0 .fresh)).run

/-- Two slices: `Zig.memcpy` checks the source's length (row 25, fixed before). -/
theorem audit_copySlices_unequal :
    auditOn (fun p => copySlices ⟨p.add 2, 2⟩ ⟨p, 1⟩) = some (.error .illegal) := by decide +kernel

/-- Candidate 3 with runtime safety on: Sema's `copyLenMismatch` check panics first. (With it
off the checker rejects the copy: `illegal-behavior/arraylen.zig`.) -/
theorem audit_copyToArraySafe_unequal :
    auditOn (fun p => copyToArraySafe (p.add 2) ⟨p, 1⟩) = some (.error .panic) := by decide +kernel
