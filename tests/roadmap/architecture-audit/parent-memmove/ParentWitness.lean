/-! Appended by `check.sh` to the 0.17.1 translation of
`tests/roadmap/illegal-behavior/parents.zig` (namespace `Parents`), after
`abbrev auditFixed : Bool := …`: `true` for the translation, `false` for it with the parent check
removed, the emission before the fix (`illegal-behavior/mutations.py parent-unchecked`). Kernel
checks (`decide +kernel`) of candidate 1 of
docs/architecture-audit/2026-12-17-parent-union-memmove-len.md: `@fieldParentPtr` of a lone
`u64` to an `auto` union (bare or tagged) is illegal behaviour (langref
`@fieldParentPtr`: the parent has no defined layout); before the fix the model returned the
pointer. -/

open Zig Parents

/-- `parent` of a lone `u64`: a fresh 8-byte block. -/
def auditLone (parent : Ptr → MemM Ptr) : Option (Except Error Unit) :=
  ((do let p ← alloc .heap 8 8; discard (parent p)).run' (mem0 .fresh)).run

/-- The outcome before the fix (a value) and after it (`.illegal`). -/
def auditWant : Option (Except Error Unit) :=
  if auditFixed then some (.error .illegal) else some (.ok ())

theorem audit_bareParent_lone : auditLone bareParent = auditWant := by decide +kernel
theorem audit_taggedParent_lone : auditLone taggedParent = auditWant := by decide +kernel
/-- The `auto` struct was checked before the fix too. The mutant removes every parent check,
the struct's included, so this control is stated for the fixed translation only. -/
theorem audit_structParent_lone :
    auditFixed = true → auditLone structParent = some (.error .illegal) := by
  decide +kernel
