import ZigLean.Sep.Fsym.AutoWP

/-!
# `fsym` walks the stops of a protocol that counts turns

The general rule of a stop (`WP.yield_charged`) has the stop's charge as a side goal
(`Proto.Charged`), and the rule for a protocol without a turn cost is its instance. Both are
`@[fsym]`. Here one thread counts the stops that it has left: the walk pays for each stop with the
caller's lemma `pay`, and a walk with one stop too many has no proof (`three_stops_unpaid`).
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace SepAuto.WPCharged

/-- One thread, whose ghost value is the number of stops that it has left. -/
def left : Proto Unit Nat where
  inv _ m := m.threads.size = 1
  init _ _ := False
  fin _ := False
  strict := true
  cost := some fun _ G => G 0 + 1

theorem pay {G : ThreadId → Nat} {N k : Nat} (h : G 0 = k + 1) : left.Charged 0 .yield N G k := by
  rintro _ ⟨⟩
  exact ⟨0, ⟨id, trivial⟩, by simp [upd], .inl (by simp only [upd_self]; omega)⟩

/-- Two stops, each paid. -/
theorem two_stops (G : ThreadId → Nat) (m : Mem) (d : Nat) (hG : G 0 = 2)
    (hi : m.threads.size = 1) :
    left.WP 0 (ConcM.yield >>= fun _ => ConcM.yield) (fun _ G' m' _ => G' 0 = 0 ∧
      m'.threads.size = 1) G m d := by
  fsym [pay, left]

/-- Every stop costs a turn: nobody is ever due. -/
theorem charged_lt {G : ThreadId → Nat} {N g : Nat} (h : left.Charged 0 .yield N G g) : g < G 0 := by
  obtain ⟨_, -, -, h | ⟨-, -, -, _, -, h⟩⟩ := h _ rfl
  · simp only [upd_self] at h; omega
  · exact h.1.elim

/-- **A third stop is not paid**: from two turns no proof goes through three stops, whatever the
post. -/
theorem three_stops_unpaid (Q : Unit → (ThreadId → Nat) → Mem → Nat → Prop) (G : ThreadId → Nat)
    (m : Mem) (hG : G 0 = 2) (hi : m.threads.size = 1) :
    ¬ left.WP 0 (ConcM.yield >>= fun _ => ConcM.yield >>= fun _ => ConcM.yield) Q G m 4 := by
  intro h
  have h0 : 0 < m.threads.size := by rw [hi]; decide
  unfold Proto.WP at h
  obtain ⟨-, g₁, -, c₁, h⟩ := h
  obtain ⟨-, g₂, -, c₂, h⟩ := h (upd G 0 g₁) m (upd_self ..) hi h0
  obtain ⟨-, g₃, -, c₃, -⟩ := h (upd (upd G 0 g₁) 0 g₂) _ (upd_self ..) hi h0
  have := charged_lt c₁
  have := charged_lt c₂
  have := charged_lt c₃
  simp only [upd_self] at *
  omega

end SepAuto.WPCharged
