import ZigLean.Loop
import ZigLean.Sep.Full.Slice

/-!
# Growth of a full u32 list

Only the growth request on a full list matters to append. The code may take the current
capacity and the requested length, or just the requested length. On a full list they differ
by one. A case must prove the exact result of its translated function on those inputs.
-/

namespace Lists.Append

open Zig Zig.Full

/-- The capacity a full list of `n - 1` items asks for when it grows to `n` items: at least `n`
(for a word `n > 0`), a word, and within half the length and `init_capacity` (32 `u32` items) of
`n`. -/
structure Growth where
  growTo : Nat → Nat
  bound : ∀ n, growTo n ≤ n + n / 2 + 32
  grows : ∀ n, 0 < n → n < 2 ^ 64 → n ≤ growTo n
  lt : ∀ n, growTo n < 2 ^ 64

namespace Growth

/-- A saturating growth step from a base no larger than the requested length, and from which one
step reaches it. -/
def fromBase (base : Nat → Nat) (hle : ∀ n, base n ≤ n)
    (hge : ∀ n, 0 < n → n ≤ base n + (base n / 2 + 32)) : Growth where
  growTo n := Min.min (base n + (base n / 2 + 32)) (2 ^ 64 - 1)
  bound n := by have := hle n; omega
  grows n h0 h := by have := hge n h0; omega
  lt n := by omega

def fromCapacity := fromBase (fun n => n - 1) (by intro n; omega) (by intro n _; omega)
def fromLength := fromBase id (fun _ => Nat.le_refl _) (by intro n _; simp only [id]; omega)

/-- Select a candidate formula by the generated function type. Each case must
still prove `Code.run` for the actual translated call. -/
class Signature (α : Type) where
  policy : Growth

scoped instance : Signature (BitVec 64 → Zig.Result (BitVec 64)) where
  policy := fromLength

scoped instance : Signature (BitVec 64 → BitVec 64 → Zig.Result (BitVec 64)) where
  policy := fromCapacity

abbrev ofCall {α : Type} [s : Signature α] (_ : α) : Growth := s.policy

/-- The source of the request is always the generated code. The capacity argument is
unused for implementations that compute the result from the new length alone. -/
structure Code extends Growth where
  call : BitVec 64 → BitVec 64 → Zig.Result (BitVec 64)
  run : ∀ c n : BitVec 64, n.toNat = c.toNat + 1 →
    call c n = pure (BitVec.ofNat 64 (growTo n.toNat))

/-- **The growth request of a full list** (`fsym`'s rule for the code's call, `n = c + 1`): its
value is the case's `growTo n`, at least `n`. -/
theorem Code.step (G : Code) {P : FAssn} (c n : BitVec 64) (h : n.toNat = c.toNat + 1) :
    FTotalTriple P (StateT.lift (G.call c n) : MemM (BitVec 64))
      (fun g => ⟪g.toNat = G.growTo n.toNat ∧ n.toNat ≤ g.toNat⟫ ⋆ P) := by
  have hv : (BitVec.ofNat 64 (G.growTo n.toNat)).toNat = G.growTo n.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (G.lt _)]
  rw [G.run c n h]
  exact (FTotalTriple.ret (Q := fun g : BitVec 64 => ⟪g.toNat = G.growTo n.toNat ∧ n.toNat ≤ g.toNat⟫ ⋆ P)
    _).pre fun _ hp => Full.sep_lift.mpr ⟨⟨hv, by rw [hv]; exact G.grows _ (by omega) n.isLt⟩, hp⟩

theorem bump_safe (x : BitVec 64) : ¬ (x / 2#64).uaddOverflow 32#64 = true := by
  have hd : (x / 2#64).toNat = x.toNat / 2 := by simp [BitVec.toNat_udiv]
  simp only [BitVec.uaddOverflow, hd]; have := x.isLt; simp; omega

theorem step_value (x : BitVec 64) :
    (Zig.addSat false x (x / 2#64 + 32#64)).toNat =
      Min.min (x.toNat + (x.toNat / 2 + 32)) (2 ^ 64 - 1) := by
  have := x.isLt
  rw [addSat_false, BitVec.toNat_add, BitVec.toNat_udiv]; simp; omega

/-- The saturating step from `x` is the growth from the length `x`. -/
theorem value (x : BitVec 64) :
    Zig.addSat false x (x / 2#64 + 32#64) = BitVec.ofNat 64 (fromLength.growTo x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [step_value, BitVec.toNat_ofNat]
  change _ = Min.min (x.toNat + (x.toNat / 2 + 32)) (2 ^ 64 - 1) % (2 ^ 64)
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **The growth loop from the capacity** (`while (true) { new = step(new); if (new >= n) return
new; }`) of a full list returns after its first round: `hb` is that round of a translation's body
over its locals `mk` and its exit `ret`. -/
theorem loop_step {σ ε : Type} (mk : BitVec 64 → σ) (ret : BitVec 64 → ε) {body : Zig.M σ ε}
    {again : ε → Bool} {c n : BitVec 64} (hn : n.toNat = c.toNat + 1)
    (hb : n.ule (Zig.addSat false c (c / 2#64 + 32#64)) = true → body.run (mk c) =
      pure (ret (Zig.addSat false c (c / 2#64 + 32#64)), mk (Zig.addSat false c (c / 2#64 + 32#64))))
    (ha : ∀ g, again (ret g) = false) :
    (Zig.loop body again).run (mk c) =
      pure (ret (BitVec.ofNat 64 (fromCapacity.growTo n.toNat)),
        mk (BitVec.ofNat 64 (fromCapacity.growTo n.toNat))) := by
  have hle : n.ule (Zig.addSat false c (c / 2#64 + 32#64)) = true := by
    have := n.isLt
    simp [BitVec.ule, step_value]
    omega
  have hv : BitVec.ofNat 64 (fromCapacity.growTo n.toNat) =
      Zig.addSat false c (c / 2#64 + 32#64) := by
    rw [hn]
    exact (value c).symm
  rw [Zig.loop_run, hb hle, hv]
  simp [ha]

end Growth
end Lists.Append
