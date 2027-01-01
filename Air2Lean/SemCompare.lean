import Air2Lean.Sem

/-!
# `==` of errors in certificates

The interpreter compares two errors by their names (`plainEq`), and so does the generated code (`Zig.ErrName`). A
certificate states that the type has no bits (`packedVal?`), after which this rule applies.
-/

namespace Air2Lean.Sem.Cert

@[air_sem] theorem plainEq_err (m n : Zig.ErrName) : plainEq (.errName m) (.errName n) = pure (m == n) := rfl

/-- The generated `!=`. -/
@[air_sem] theorem not_beqErr (m n : Zig.ErrName) : (!(m == n)) = (m != n) := rfl

end Air2Lean.Sem.Cert
