import ZigLean.Mem.Width
import ZigLean.Sep.Alloc.Wrappers
import ZigLean.Sep.Fsym.AutoThread

/-! The step rules of the `std.mem.Allocator` wrappers (`Wrappers.lean`) that a 32-bit translation
needs besides: `@returnAddress()` at any pointer width. -/

namespace Zig

variable {P : FAssn} {w : PtrWidth}

/-- **`@returnAddress()`** on a target of any width reads the oracle; every assertion stays. -/
@[fsym] theorem FTotalTriple.returnAddressOf :
    FTotalTriple P (Zig.returnAddressOf w) (fun _ => P) := by
  rw [Zig.returnAddressOf, map_eq_pure_bind]
  exact (FTotalTriple.returnAddress (P := P)).bind fun _ => FTotalTriple.ret (Q := fun _ => P) _

/-- **`@returnAddress()`** on a target of any width is local. -/
@[fsym_provider] theorem ThreadLocal.returnAddressOf :
    ThreadLocal P (Zig.returnAddressOf w) := by
  rw [Zig.returnAddressOf, map_eq_pure_bind]
  exact arbitraryWord_map _

end Zig
