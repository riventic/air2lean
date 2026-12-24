import ZigLean.Mem.ErrWidth

/-! The bits of an error code under the two limits of `try_widths.zig`: named, so that the module of
one width is the module of the other with the name replaced (`check.sh`). -/

namespace TryLifetimes

/-- `--error-limit 1000`: a code in two bytes. -/
abbrev Bits10 : Nat := 10

/-- `--error-limit 100000`: a code in four bytes. -/
abbrev Bits17 : Nat := 17

end TryLifetimes
