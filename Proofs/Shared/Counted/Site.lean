import Proofs.Shared.Counted.Loop
import ZigLean.Sep.Sync.StructRest

/-!
# Where a counted client's struct is

`Counted.Site` is what the protocols of the counted clients (`Proofs/Shared/Counted/Loop.lean`) over a
semaphore and over a reader/writer lock (`Proofs/Sync/SemCounter/`, `Proofs/Sync/RwRead/`) need to know
of a program: the struct's block and the environment of its sync objects (`StructSite`), the offset
`so` of the sync object and the contended value `c` of its mutexes. The clients over `std.Io`'s objects
have a 16-byte `io` before the object, whose mutexes are `Io.Mutex` (contended value 2); those over
`std.Thread`'s have none, and `Thread.Mutex`'s contended value (3 on Linux). Every other offset is a
distance from `so`, so a protocol is stated once for both.
-/

namespace Zig
namespace Counted

/-- The struct of a counted client (module doc). -/
class Site extends StructSite where
  /-- The offset of the sync object: the size of the `io` before it, or 0 with none. -/
  so : Nat
  so_ok : so = 0 ∨ so = 16 := by decide
  /-- The contended value of the object's mutexes. -/
  c : Nat
  c_ok : c = 1 ∨ c = 2 ∨ c = 3 := by decide

theorem Site.so_mod [Site] : Site.so % 8 = 0 := by
  rcases Site.so_ok with h | h <;> rw [h]

theorem Site.so_le [Site] : Site.so ≤ 16 := by
  rcases Site.so_ok with h | h <;> rw [h] <;> decide

/-- The sync object's pointer is a field pointer of the struct, whichever head the struct has. -/
theorem objPtr_run [Site] {p : Ptr} {m : Mem}
    (h : (ptrProject p (·.add (Site.so : Int))).run m = pure (p.add (Site.so : Int), m)) :
    (objPtr Site.so p).run m = pure (p.add (Site.so : Int), m) := by
  rcases Site.so_ok with e | e <;> rw [e] at h ⊢
  · rw [objPtr_zero, show p.add ((0 : Nat) : Int) = p by simp [Ptr.add]]; rfl
  · exact h

/-- With no `io` in the struct, a call's `io` is the contract's argument, and nothing is read. -/
theorem ioOf_none [Site] (h : Site.so = 0) (p : Ptr) : (ioOf Site.so p : MemM Io) = pure ⟨⟩ := by
  rw [h]; rfl

/-- With an `io` in the struct, a call reads it. -/
theorem ioOf_some [Site] (h : Site.so = 16) (p : Ptr) : (ioOf Site.so p : MemM Io) = load Io 8 p := by
  rw [h]; rfl

end Counted
end Zig
