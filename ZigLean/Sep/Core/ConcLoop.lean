import ZigLean.Sep.Core.Conc

/-!
# One turn of a concurrent loop

`CM.loop_run` is `Zig.loop_run` (`Core/Loop.lean`) for the body of a concurrent function: a loop
over a linked list is then proved by induction on the list, with each turn walked by `fsym`, and
needs no loop invariant. A loop that no list bounds takes `CTriple.loop`.
-/

namespace Zig

/-- One turn of a loop in `CM`: the body, then the loop again or the exit. -/
theorem CM.loop_run {Tgt σ ε : Type} (body : CM Tgt σ ε) (again : ε → Bool) (s : σ) :
    (Zig.loop body again).run s = body.run s >>= fun r =>
      if again r.1 then (Zig.loop body again).run r.2 else pure r := by
  conv => lhs; rw [Zig.loop]
  rw [StateT.run_bind]
  congr 1; funext r; obtain ⟨e, s'⟩ := r
  cases again e <;> rfl

end Zig
